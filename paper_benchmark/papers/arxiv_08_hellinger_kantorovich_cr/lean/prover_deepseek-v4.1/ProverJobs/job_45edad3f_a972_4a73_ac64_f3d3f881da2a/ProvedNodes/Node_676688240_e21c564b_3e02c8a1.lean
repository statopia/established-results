import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_1002929247_7c440292_aed86e90
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_1929103675_58d526d1_2ec67999
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_3307528939_afce2c81_f7223d53
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_622212033_760ebb28_d2a0d265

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
theorem weighted_cs_segment_inequality_e21c564b : ∀ (d p n : ℕ) (hp : 0 < p) (hn : 0 < n)
    (Θ : Set (ParamSpace p)) (hΘ : IsOpen Θ)
    (P : ParamSpace p → Measure (DataSpace d))
    (hP : ∀ ϑ ∈ Θ, InP2ac (P ϑ))
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (φ : ParamSpace p → Fin p → DataSpace d → ℝ)
    (hHK : HKRegular lam P Θ φ)
    (hint1 : ∀ ϑ ∈ Θ, ∀ ℓ k : Fin p,
      Integrable (fun x : DataSpace d => φ ϑ ℓ x * φ ϑ k x) (P ϑ))
    (hint2 : ∀ ϑ ∈ Θ, ∀ ℓ k : Fin p,
      Integrable (fun x : DataSpace d =>
        gradInner (hkRep (P ϑ) (φ ϑ ℓ)) (hkRep (P ϑ) (φ ϑ k)) x) (P ϑ))
    (T : (Fin n → DataSpace d) → ParamSpace p)
    (hT : IsEstimatorClass n Θ P T)
    (θ : ParamSpace p) (hθ : θ ∈ Θ)
    (a b : ParamSpace p) (δ : ℝ) (hδ : 0 < δ)
    (hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, θ + s • (δ • b) ∈ Θ),
    ∀ᵐ s ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      (∑ ℓ : Fin p, a ℓ * b ℓ) ^ 2
        ≤ (∑ ℓ : Fin p, ∑ k : Fin p,
              a ℓ * (lam * varMatrix n P (θ + s • (δ • b)) T ℓ k
                     + (1 - lam) * senMatrix n P (θ + s • (δ • b)) T ℓ k) * a k)
          * ((n : ℝ) * ∑ ℓ : Fin p, ∑ k : Fin p,
              b ℓ * infoMatrix lam P φ (θ + s • (δ • b)) ℓ k * b k) := by
  /- @proof-region region.target-node.session.ac0ba81df0c6e411 begin -/
  intro d p n hp hn Θ hΘ P hP lam hlam0 hlam1 φ hHK hint1 hint2 T hT θ hθ a b δ hδ hseg
  have hpair := score_jacobian_pairing_58d526d1 d p n hp hn Θ hΘ P hP lam hlam0 hlam1 φ hHK hint1 hint2 T hT θ hθ a b δ hδ hseg
  have hdir := hk_directional_score_centering_760ebb28 d p hp Θ P hP lam hlam0 hlam1 φ hHK hint1 hint2 θ hθ (δ • b) (by simpa [smul_smul] using hseg)
  have hcenter : ∀ᵐ s ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      (∫ x : DataSpace d,
        (∑ k : Fin p, b k * φ (θ + s • (δ • b)) k x)
        ∂(P (θ + s • (δ • b)))) = 0 := by
    filter_upwards [hdir.2] with s hs
    have hs' : (∫ x : DataSpace d,
        δ * (∑ k : Fin p, b k * φ (θ + s • (δ • b)) k x)
        ∂(P (θ + s • (δ • b)))) = 0 := by
      simpa [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc] using hs
    rw [MeasureTheory.integral_const_mul] at hs'
    exact (mul_eq_zero.mp hs').resolve_left hδ.ne'
  filter_upwards [hpair, hcenter, ae_restrict_mem measurableSet_Ioo] with s hsp hsc hsIoo
  let ts : ParamSpace p := θ + s • (δ • b)
  let ν : Measure (Fin n → DataSpace d) := prodMeasure n P ts
  let A : (Fin n → DataSpace d) → ℝ :=
    fun X => ∑ l : Fin p, a l * (T X l - ts l)
  let B : (Fin n → DataSpace d) → ℝ :=
    fun X => ∑ i : Fin n, ∑ k : Fin p, b k * φ ts k (X i)
  let U : Fin n × Fin d → (Fin n → DataSpace d) → ℝ :=
    fun ic X => ∑ l : Fin p, a l * partialJac T ic.1 X l ic.2
  let V : Fin n × Fin d → (Fin n → DataSpace d) → ℝ :=
    fun ic X => ∑ k : Fin p, b k * pderiv (hkRep (P ts) (φ ts k)) (X ic.1) ic.2
  change (∑ l : Fin p, a l * b l) ^ 2 ≤
    (∑ l : Fin p, ∑ k : Fin p,
      a l * (lam * varMatrix n P ts T l k + (1 - lam) * senMatrix n P ts T l k) * a k) *
    ((n : ℝ) * ∑ l : Fin p, ∑ k : Fin p,
      b l * infoMatrix lam P φ ts l k * b k)
  have hUVpoint : ∀ X : Fin n → DataSpace d,
      (∑ ic : Fin n × Fin d, U ic X * V ic X) =
        (∑ i : Fin n, ∑ l : Fin p, ∑ k : Fin p, ∑ c : Fin d,
          a l * b k * partialJac T i X l c *
            pderiv (hkRep (P ts) (φ ts k)) (X i) c) := by
    intro X
    calc
      ∑ ic : Fin n × Fin d, U ic X * V ic X
          = ∑ i : Fin n, ∑ c : Fin d,
              (∑ l : Fin p, a l * partialJac T i X l c) *
                (∑ k : Fin p, b k *
                  pderiv (hkRep (P ts) (φ ts k)) (X i) c) := by
            simp [U, V, Fintype.sum_prod_type]
      _ = ∑ i : Fin n, ∑ c : Fin d, ∑ l : Fin p, ∑ k : Fin p,
              (a l * partialJac T i X l c) *
                (b k * pderiv (hkRep (P ts) (φ ts k)) (X i) c) := by
            simp [Finset.sum_mul_sum]
      _ = ∑ i : Fin n, ∑ l : Fin p, ∑ c : Fin d, ∑ k : Fin p,
              (a l * partialJac T i X l c) *
                (b k * pderiv (hkRep (P ts) (φ ts k)) (X i) c) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.sum_comm]
      _ = ∑ i : Fin n, ∑ l : Fin p, ∑ k : Fin p, ∑ c : Fin d,
              (a l * partialJac T i X l c) *
                (b k * pderiv (hkRep (P ts) (φ ts k)) (X i) c) := by
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro l _
            rw [Finset.sum_comm]
      _ = ∑ i : Fin n, ∑ l : Fin p, ∑ k : Fin p, ∑ c : Fin d,
              a l * b k * partialJac T i X l c *
                pderiv (hkRep (P ts) (φ ts k)) (X i) c := by
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro l _
            apply Finset.sum_congr rfl
            intro k _
            apply Finset.sum_congr rfl
            intro c _
            ring
  have hsp' : (∑ l : Fin p, a l * b l) =
      lam * (∫ X : Fin n → DataSpace d, A X * B X ∂ν) +
      (1 - lam) * (∫ X : Fin n → DataSpace d,
        (∑ ic : Fin n × Fin d, U ic X * V ic X) ∂ν) := by
    simp only [hUVpoint]
    simpa [A, B, ν, ts, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm] using hsp
  have hsIcc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hsIoo.1, le_of_lt hsIoo.2⟩
  have htsΘ : ts ∈ Θ := by simpa [ts] using hseg s hsIcc
  rcases hT with ⟨hTloc, hTint, hTmean, hTvar, hTsen, hTcontVar, hTcontSen⟩
  have hA2 : Integrable (fun X : Fin n → DataSpace d => (A X) ^ 2) ν := by
    have hterm : ∀ q : Fin p × Fin p, Integrable
        (fun X : Fin n → DataSpace d =>
          (a q.1 * a q.2) *
            ((T X q.1 - ts q.1) * (T X q.2 - ts q.2))) ν := by
      intro q
      simpa [ν] using
        (hTvar ts htsΘ q.1 q.2).const_mul (a q.1 * a q.2)
    have hsum := integrable_finset_sum
      (s := (Finset.univ : Finset (Fin p × Fin p)))
      (f := fun q X =>
        (a q.1 * a q.2) *
          ((T X q.1 - ts q.1) * (T X q.2 - ts q.2)))
      (fun q _ => hterm q)
    simpa [A, sq, Finset.sum_mul_sum, Fintype.sum_prod_type,
      mul_assoc, mul_comm, mul_left_comm] using hsum
  set g : DataSpace d → ℝ :=
    fun y => ∑ k : Fin p, b k * φ ts k y with hg_def
  have hφmeas : ∀ k : Fin p,
      AEStronglyMeasurable (fun y : DataSpace d => φ ts k y) (P ts) := by
    intro k
    rcases hHK.1 ts htsΘ k with ⟨r, hrLip, hrEq, hrInt⟩
    let hex : ∃ r : DataSpace d → ℝ,
        LocallyLipschitz r ∧ φ ts k =ᵐ[P ts] r := ⟨r, hrLip, hrEq⟩
    have hhkLip : LocallyLipschitz (hkRep (P ts) (φ ts k)) := by
      dsimp [hkRep]
      rw [dif_pos hex]
      exact (Classical.choose_spec hex).1
    have hhkEq : φ ts k =ᵐ[P ts] hkRep (P ts) (φ ts k) := by
      dsimp [hkRep]
      rw [dif_pos hex]
      exact (Classical.choose_spec hex).2
    exact (hhkLip.continuous.aestronglyMeasurable).congr hhkEq.symm
  have hg_meas : AEStronglyMeasurable g (P ts) := by
    rw [hg_def]
    have hs := Finset.aestronglyMeasurable_sum
      (s := (Finset.univ : Finset (Fin p)))
      (f := fun k y => b k * φ ts k y)
      (fun k _ => (hφmeas k).const_mul (b k))
    refine hs.congr ?_
    filter_upwards with y
    simp [Finset.sum_apply]
  have hprobTs : IsProbabilityMeasure (P ts) := (hP ts htsΘ).1
  have hMP : ∀ i : Fin n, MeasurePreserving (Function.eval i) ν (P ts) := by
    intro i
    haveI : IsProbabilityMeasure (P ts) := hprobTs
    simpa [ν, prodMeasure] using
      (measurePreserving_eval (fun _ : Fin n => P ts) i)
  have hgXi_aes : ∀ i : Fin n,
      AEStronglyMeasurable (fun X : Fin n → DataSpace d => g (X i)) ν :=
    fun i => hg_meas.comp_measurePreserving (hMP i)
  have hB_eq : B = fun X : Fin n → DataSpace d =>
      ∑ i ∈ (Finset.univ : Finset (Fin n)), g (X i) := by
    funext X
    simp [B, hg_def]
  let gcoord : Fin n → (Fin n → DataSpace d) → ℝ :=
    fun i (X : Fin n → DataSpace d) => g (X i)
  have hB_aes : AEStronglyMeasurable B ν := by
    rw [hB_eq]
    have hs := Finset.aestronglyMeasurable_sum
      (s := (Finset.univ : Finset (Fin n)))
      (f := gcoord)
      (fun i _ => hgXi_aes i)
    refine hs.congr ?_
    filter_upwards with X
    simp [Finset.sum_apply, gcoord]
  have hg2 : Integrable (fun y : DataSpace d => (g y) ^ 2) (P ts) := by
    have hterm : ∀ q : Fin p × Fin p, Integrable
        (fun y : DataSpace d =>
          (b q.1 * b q.2) * (φ ts q.1 y * φ ts q.2 y)) (P ts) := by
      intro q
      simpa [mul_assoc] using
        (hint1 ts htsΘ q.1 q.2).const_mul (b q.1 * b q.2)
    have hsum := integrable_finset_sum
      (s := (Finset.univ : Finset (Fin p × Fin p)))
      (f := fun q y =>
        (b q.1 * b q.2) * (φ ts q.1 y * φ ts q.2 y))
      (fun q _ => hterm q)
    simpa [hg_def, sq, Finset.sum_mul_sum, Fintype.sum_prod_type,
      mul_assoc, mul_comm, mul_left_comm] using hsum
  have hB2 : Integrable (fun X : Fin n → DataSpace d => (B X) ^ 2) ν := by
    have hgi2 : ∀ i : Fin n,
        Integrable (fun X : Fin n → DataSpace d => (g (X i)) ^ 2) ν := by
      intro i
      exact ((hMP i).integrable_comp hg2.aestronglyMeasurable).2 hg2
    have hsum2 : Integrable
        (fun X : Fin n → DataSpace d =>
          ∑ i ∈ (Finset.univ : Finset (Fin n)), (g (X i)) ^ 2) ν := by
      classical
      refine Finset.induction_on (Finset.univ : Finset (Fin n)) ?_ ?_
      · simpa using (integrable_zero ℝ ν :
          Integrable (fun _ : Fin n → DataSpace d => (0 : ℝ)) ν)
      · intro a s ha hs
        simpa [Finset.sum_insert ha] using (hgi2 a).add hs
    have hMajor : Integrable
        (fun X : Fin n → DataSpace d =>
          (n : ℝ) * ∑ i ∈ (Finset.univ : Finset (Fin n)), (g (X i)) ^ 2) ν :=
      hsum2.const_mul (n : ℝ)
    have hB2_aes : AEStronglyMeasurable
        (fun X : Fin n → DataSpace d => (B X) ^ 2) ν := by
      simpa [sq] using hB_aes.mul hB_aes
    refine Integrable.mono' hMajor hB2_aes ?_
    refine Filter.Eventually.of_forall (fun X => ?_)
    have hineq := sq_sum_le_card_mul_sum_sq
      (s := (Finset.univ : Finset (Fin n)))
      (f := fun i : Fin n => g (X i))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (B X))]
    simpa [hB_eq, Finset.card_univ, Fintype.card_fin] using hineq
  have hU2 : Integrable (fun X : Fin n → DataSpace d =>
      ∑ ic : Fin n × Fin d, (U ic X) ^ 2) ν := by
    have hterm : ∀ q : Fin p × Fin p, Integrable
        (fun X : Fin n → DataSpace d =>
          (a q.1 * a q.2) *
            (∑ i : Fin n, ∑ c : Fin d,
              partialJac T i X q.1 c * partialJac T i X q.2 c)) ν := by
      intro q
      simpa [ν] using
        (hTsen ts htsΘ q.1 q.2).const_mul (a q.1 * a q.2)
    have hsum := integrable_finset_sum
      (s := (Finset.univ : Finset (Fin p × Fin p)))
      (f := fun q X =>
        (a q.1 * a q.2) *
          (∑ i : Fin n, ∑ c : Fin d,
            partialJac T i X q.1 c * partialJac T i X q.2 c))
      (fun q _ => hterm q)
    have hnorm_eq : ∀ X : Fin n → DataSpace d,
        (∑ ic : Fin n × Fin d, (U ic X) ^ 2) =
          ∑ q : Fin p × Fin p,
            (a q.1 * a q.2) *
              (∑ i : Fin n, ∑ c : Fin d,
                partialJac T i X q.1 c * partialJac T i X q.2 c) := by
      intro X
      calc
        ∑ ic : Fin n × Fin d, (U ic X) ^ 2
            = ∑ i : Fin n, ∑ c : Fin d, ∑ l : Fin p, ∑ k : Fin p,
                (a l * partialJac T i X l c) *
                  (a k * partialJac T i X k c) := by
              simp [U, Fintype.sum_prod_type, sq, Finset.sum_mul_sum]
        _ = ∑ i : Fin n, ∑ l : Fin p, ∑ c : Fin d, ∑ k : Fin p,
                (a l * partialJac T i X l c) *
                  (a k * partialJac T i X k c) := by
              apply Finset.sum_congr rfl
              intro i _
              rw [Finset.sum_comm]
        _ = ∑ l : Fin p, ∑ i : Fin n, ∑ c : Fin d, ∑ k : Fin p,
                (a l * partialJac T i X l c) *
                  (a k * partialJac T i X k c) := by
              rw [Finset.sum_comm]
        _ = ∑ l : Fin p, ∑ i : Fin n, ∑ k : Fin p, ∑ c : Fin d,
                (a l * partialJac T i X l c) *
                  (a k * partialJac T i X k c) := by
              apply Finset.sum_congr rfl
              intro l _
              apply Finset.sum_congr rfl
              intro i _
              rw [Finset.sum_comm]
        _ = ∑ l : Fin p, ∑ k : Fin p, ∑ i : Fin n, ∑ c : Fin d,
                (a l * partialJac T i X l c) *
                  (a k * partialJac T i X k c) := by
              apply Finset.sum_congr rfl
              intro l _
              rw [Finset.sum_comm]
        _ = ∑ q : Fin p × Fin p,
              (a q.1 * a q.2) *
                (∑ i : Fin n, ∑ c : Fin d,
                  partialJac T i X q.1 c * partialJac T i X q.2 c) := by
              rw [Fintype.sum_prod_type]
              simp [Finset.mul_sum, Finset.sum_mul,
                mul_assoc, mul_comm, mul_left_comm]
    simpa [hnorm_eq] using hsum
  set v : DataSpace d → ℝ := fun y =>
    ∑ c : Fin d,
      (∑ k : Fin p, b k * pderiv (hkRep (P ts) (φ ts k)) y c) ^ 2 with hv_def
  have hv : Integrable v (P ts) := by
    have hterm : ∀ q : Fin p × Fin p, Integrable
        (fun y : DataSpace d =>
          (b q.1 * b q.2) *
            gradInner (hkRep (P ts) (φ ts q.1))
              (hkRep (P ts) (φ ts q.2)) y) (P ts) := by
      intro q
      simpa [mul_assoc] using
        (hint2 ts htsΘ q.1 q.2).const_mul (b q.1 * b q.2)
    have hsum := integrable_finset_sum
      (s := (Finset.univ : Finset (Fin p × Fin p)))
      (f := fun q y =>
        (b q.1 * b q.2) *
          gradInner (hkRep (P ts) (φ ts q.1))
            (hkRep (P ts) (φ ts q.2)) y)
      (fun q _ => hterm q)
    have hveq : ∀ y : DataSpace d,
        v y = ∑ q : Fin p × Fin p,
          (b q.1 * b q.2) *
            gradInner (hkRep (P ts) (φ ts q.1))
              (hkRep (P ts) (φ ts q.2)) y := by
      intro y
      calc
        v y = ∑ c : Fin d, ∑ k : Fin p, ∑ l : Fin p,
              (b k * pderiv (hkRep (P ts) (φ ts k)) y c) *
                (b l * pderiv (hkRep (P ts) (φ ts l)) y c) := by
              simp [hv_def, sq, Finset.sum_mul_sum]
        _ = ∑ k : Fin p, ∑ c : Fin d, ∑ l : Fin p,
              (b k * pderiv (hkRep (P ts) (φ ts k)) y c) *
                (b l * pderiv (hkRep (P ts) (φ ts l)) y c) := by
              rw [Finset.sum_comm]
        _ = ∑ k : Fin p, ∑ l : Fin p, ∑ c : Fin d,
              (b k * pderiv (hkRep (P ts) (φ ts k)) y c) *
                (b l * pderiv (hkRep (P ts) (φ ts l)) y c) := by
              apply Finset.sum_congr rfl
              intro k _
              rw [Finset.sum_comm]
        _ = ∑ q : Fin p × Fin p,
              (b q.1 * b q.2) *
                gradInner (hkRep (P ts) (φ ts q.1))
                  (hkRep (P ts) (φ ts q.2)) y := by
              rw [Fintype.sum_prod_type]
              simp [gradInner, Finset.mul_sum, Finset.sum_mul,
                mul_assoc, mul_comm, mul_left_comm]
    have hv_eq : v = (fun y : DataSpace d =>
        ∑ q : Fin p × Fin p,
          (b q.1 * b q.2) *
            gradInner (hkRep (P ts) (φ ts q.1))
              (hkRep (P ts) (φ ts q.2)) y) := funext hveq
    rw [hv_eq]
    exact hsum
  have hV2 : Integrable (fun X : Fin n → DataSpace d =>
      ∑ ic : Fin n × Fin d, (V ic X) ^ 2) ν := by
    have hprobTs : IsProbabilityMeasure (P ts) := (hP ts htsΘ).1
    have hMP : ∀ i : Fin n, MeasurePreserving (Function.eval i) ν (P ts) := by
      intro i
      haveI : IsProbabilityMeasure (P ts) := hprobTs
      simpa [ν, prodMeasure] using
        (measurePreserving_eval (fun _ : Fin n => P ts) i)
    have hvi : ∀ i : Fin n, Integrable (fun X : Fin n → DataSpace d => v (X i)) ν := by
      intro i
      exact ((hMP i).integrable_comp hv.aestronglyMeasurable).2 hv
    have hsum : Integrable
        (fun X : Fin n → DataSpace d => ∑ i ∈ (Finset.univ : Finset (Fin n)), v (X i)) ν := by
      classical
      refine Finset.induction_on (Finset.univ : Finset (Fin n)) ?_ ?_
      · simpa using (integrable_zero ℝ ν :
          Integrable (fun _ : Fin n → DataSpace d => (0 : ℝ)) ν)
      · intro a s ha hs
        simpa [Finset.sum_insert ha] using (hvi a).add hs
    have hsum_eq : (fun X : Fin n → DataSpace d =>
        ∑ ic : Fin n × Fin d, (V ic X) ^ 2) =
        (fun X : Fin n → DataSpace d => ∑ i : Fin n, v (X i)) := by
      funext X
      simp [V, hv_def, Fintype.sum_prod_type]
    rw [hsum_eq]
    exact hsum
  have hproj : ∀ l : Fin p,
      Continuous (fun X : Fin n → DataSpace d => T X l) :=
    fun l => (continuous_apply l).comp hTloc.continuous
  have hAcont : Continuous A := by
    dsimp [A]
    exact continuous_finset_sum _ (fun l _ =>
      continuous_const.mul ((hproj l).sub continuous_const))
  have hA_aes : AEStronglyMeasurable A ν := hAcont.aestronglyMeasurable
  have hAB : Integrable (fun X : Fin n → DataSpace d => A X * B X) ν := by
    have hAB_aes : AEStronglyMeasurable
        (fun X : Fin n → DataSpace d => A X * B X) ν := hA_aes.mul hB_aes
    have hmajor : Integrable
        (fun X : Fin n → DataSpace d => (A X) ^ 2 + (B X) ^ 2) ν := hA2.add hB2
    refine Integrable.mono' hmajor hAB_aes ?_
    refine Filter.Eventually.of_forall (fun X => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_nonneg (|A X| - |B X|), sq_abs (A X), sq_abs (B X)]
  have hUV : Integrable
      (fun X : Fin n → DataSpace d => ∑ ic : Fin n × Fin d, U ic X * V ic X) ν := by
    have hUmeas : ∀ ic : Fin n × Fin d, Measurable (fun X => U ic X) := by
      intro ic
      rcases ic with ⟨i, c⟩
      have hpartmeas : ∀ l : Fin p,
          Measurable (fun X : Fin n → DataSpace d =>
            partialJac T i X l c) := by
        intro l
        have hupdate_cont : Continuous
            (fun p : (Fin n → DataSpace d) × DataSpace d =>
              Function.update p.1 i p.2) := by
          apply continuous_pi
          intro j
          by_cases hj : j = i
          · subst j
            simpa [Function.update_self] using
              (continuous_snd : Continuous
                (fun p : (Fin n → DataSpace d) × DataSpace d => p.2))
          · simpa [Function.update_of_ne hj] using
              ((continuous_apply j).comp
                (continuous_fst : Continuous
                  (fun p : (Fin n → DataSpace d) × DataSpace d => p.1)))
        have hfcont : Continuous
            (Function.uncurry (fun (X : Fin n → DataSpace d) (y : DataSpace d) =>
              T (Function.update X i y) l)) := by
          exact (hproj l).comp hupdate_cont
        have hparam := measurable_fderiv_apply_const_with_param
          (𝕜 := ℝ) hfcont (Pi.single c (1 : ℝ))
        have hmk : Measurable
            (fun X : Fin n → DataSpace d => (X, X i)) :=
          (continuous_id.prodMk (continuous_apply i)).measurable
        have hcomp := hparam.comp hmk
        simpa [partialJac, pderiv, Function.comp_def] using hcomp
      simpa [U, Finset.sum_apply] using Finset.measurable_sum
        (s := (Finset.univ : Finset (Fin p)))
        (f := fun l X => a l * partialJac T i X l c)
        (fun l _ => measurable_const.mul (hpartmeas l))
    have hVmeas : ∀ ic : Fin n × Fin d, Measurable (fun X => V ic X) := by
      intro ic
      rcases ic with ⟨i, c⟩
      have hpmeas : ∀ k : Fin p, Measurable (fun y : DataSpace d =>
          pderiv (hkRep (P ts) (φ ts k)) y c) := by
        intro k
        simpa [pderiv] using
          measurable_fderiv_apply_const ℝ (hkRep (P ts) (φ ts k))
            (Pi.single c (1 : ℝ))
      simpa [V, Finset.sum_apply] using Finset.measurable_sum
        (s := (Finset.univ : Finset (Fin p)))
        (f := fun k : Fin p => fun X : Fin n → DataSpace d =>
          b k * pderiv (hkRep (P ts) (φ ts k)) (X i) c)
        (fun k _ =>
          measurable_const.mul ((hpmeas k).comp ((continuous_apply i).measurable)))
    have hUVaes : AEStronglyMeasurable
        (fun X : Fin n → DataSpace d =>
          ∑ ic : Fin n × Fin d, U ic X * V ic X) ν := by
      exact (Finset.measurable_sum
        (s := (Finset.univ : Finset (Fin n × Fin d)))
        (f := fun ic X => U ic X * V ic X)
        (fun ic _ => (hUmeas ic).mul (hVmeas ic))).aestronglyMeasurable
    have hmajor : Integrable
        (fun X : Fin n → DataSpace d =>
          (∑ ic : Fin n × Fin d, (U ic X) ^ 2) +
          (∑ ic : Fin n × Fin d, (V ic X) ^ 2)) ν := hU2.add hV2
    refine Integrable.mono' hmajor hUVaes ?_
    refine Filter.Eventually.of_forall (fun X => ?_)
    rw [Real.norm_eq_abs]
    calc
      |∑ ic : Fin n × Fin d, U ic X * V ic X|
          ≤ ∑ ic : Fin n × Fin d, |U ic X * V ic X| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ ic : Fin n × Fin d, |U ic X| * |V ic X| := by
            simp [abs_mul]
      _ ≤ ∑ ic : Fin n × Fin d, ((U ic X) ^ 2 + (V ic X) ^ 2) := by
            apply Finset.sum_le_sum
            intro ic _
            nlinarith [sq_nonneg (|U ic X| - |V ic X|),
              sq_abs (U ic X), sq_abs (V ic X)]
      _ = (∑ ic : Fin n × Fin d, (U ic X) ^ 2) +
            (∑ ic : Fin n × Fin d, (V ic X) ^ 2) := by
            rw [Finset.sum_add_distrib]
  let WA2 : (Fin n → DataSpace d) → ℝ :=
    fun X => lam * (A X) ^ 2 +
      (1 - lam) * ∑ ic : Fin n × Fin d, (U ic X) ^ 2
  let WB2 : (Fin n → DataSpace d) → ℝ :=
    fun X => lam * (B X) ^ 2 +
      (1 - lam) * ∑ ic : Fin n × Fin d, (V ic X) ^ 2
  let WAB : (Fin n → DataSpace d) → ℝ :=
    fun X => lam * (A X * B X) +
      (1 - lam) * ∑ ic : Fin n × Fin d, U ic X * V ic X
  have hWA2 : Integrable WA2 ν :=
    (hA2.const_mul lam).add (hU2.const_mul (1 - lam))
  have hWB2 : Integrable WB2 ν :=
    (hB2.const_mul lam).add (hV2.const_mul (1 - lam))
  have hWAB : Integrable WAB ν :=
    (hAB.const_mul lam).add (hUV.const_mul (1 - lam))
  set Pw : ℝ := ∫ X : Fin n → DataSpace d, WA2 X ∂ν with hPw_def
  set Qw : ℝ := ∫ X : Fin n → DataSpace d, WB2 X ∂ν with hQw_def
  set Rw : ℝ := ∫ X : Fin n → DataSpace d, WAB X ∂ν with hRw_def
  have hPw_nonneg : 0 ≤ Pw := by
    rw [hPw_def]
    refine integral_nonneg (fun X => ?_)
    have hsumU : 0 ≤ ∑ ic : Fin n × Fin d, (U ic X) ^ 2 :=
      Finset.sum_nonneg (fun ic _ => sq_nonneg (U ic X))
    have h1 : 0 ≤ lam * (A X) ^ 2 := mul_nonneg hlam0 (sq_nonneg (A X))
    have h2 : 0 ≤ (1 - lam) * ∑ ic : Fin n × Fin d, (U ic X) ^ 2 :=
      mul_nonneg (sub_nonneg.mpr hlam1) hsumU
    exact add_nonneg h1 h2
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * Pw - (2 * t) * Rw + Qw := by
    intro t
    have hsum_expand : ∀ X : Fin n → DataSpace d,
        (∑ ic : Fin n × Fin d, (t * U ic X - V ic X) ^ 2) =
          t ^ 2 * (∑ ic : Fin n × Fin d, (U ic X) ^ 2) -
            (2 * t) * (∑ ic : Fin n × Fin d, U ic X * V ic X) +
            (∑ ic : Fin n × Fin d, (V ic X) ^ 2) := by
      intro X
      calc
        (∑ ic : Fin n × Fin d, (t * U ic X - V ic X) ^ 2)
            = ∑ ic : Fin n × Fin d,
                (t ^ 2 * (U ic X) ^ 2 -
                  (2 * t) * (U ic X * V ic X) + (V ic X) ^ 2) := by
              apply Finset.sum_congr rfl
              intro ic _
              ring
        _ = (∑ ic : Fin n × Fin d, t ^ 2 * (U ic X) ^ 2) -
              (∑ ic : Fin n × Fin d, (2 * t) * (U ic X * V ic X)) +
              (∑ ic : Fin n × Fin d, (V ic X) ^ 2) := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = t ^ 2 * (∑ ic : Fin n × Fin d, (U ic X) ^ 2) -
              (2 * t) * (∑ ic : Fin n × Fin d, U ic X * V ic X) +
              (∑ ic : Fin n × Fin d, (V ic X) ^ 2) := by
              rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hpoint : (fun X : Fin n → DataSpace d =>
        lam * (t * A X - B X) ^ 2 +
          (1 - lam) * ∑ ic : Fin n × Fin d, (t * U ic X - V ic X) ^ 2) =
        (fun X : Fin n → DataSpace d =>
          t ^ 2 * WA2 X - (2 * t) * WAB X + WB2 X) := by
      funext X
      rw [show (∑ ic : Fin n × Fin d, (t * U ic X - V ic X) ^ 2) =
          t ^ 2 * (∑ ic : Fin n × Fin d, (U ic X) ^ 2) -
            (2 * t) * (∑ ic : Fin n × Fin d, U ic X * V ic X) +
            (∑ ic : Fin n × Fin d, (V ic X) ^ 2) from hsum_expand X]
      dsimp [WA2, WB2, WAB]
      ring
    have hnonneg : 0 ≤ ∫ X : Fin n → DataSpace d,
        (lam * (t * A X - B X) ^ 2 +
          (1 - lam) * ∑ ic : Fin n × Fin d, (t * U ic X - V ic X) ^ 2) ∂ν := by
      refine integral_nonneg (fun X => ?_)
      have hsumUV : 0 ≤ ∑ ic : Fin n × Fin d, (t * U ic X - V ic X) ^ 2 :=
        Finset.sum_nonneg (fun ic _ => sq_nonneg (t * U ic X - V ic X))
      exact add_nonneg (mul_nonneg hlam0 (sq_nonneg _))
        (mul_nonneg (sub_nonneg.mpr hlam1) hsumUV)
    rw [hpoint] at hnonneg
    have hIntEq : (∫ X : Fin n → DataSpace d,
        (t ^ 2 * WA2 X - (2 * t) * WAB X + WB2 X) ∂ν) =
        t ^ 2 * Pw - (2 * t) * Rw + Qw := by
      have hsubInt : Integrable
          (fun X : Fin n → DataSpace d => t ^ 2 * WA2 X - (2 * t) * WAB X) ν :=
        (hWA2.const_mul (t ^ 2)).sub (hWAB.const_mul (2 * t))
      rw [integral_add hsubInt hWB2, integral_sub
        (hWA2.const_mul (t ^ 2)) (hWAB.const_mul (2 * t))]
      rw [integral_const_mul, integral_const_mul]
    linarith
  have hcs : Rw ^ 2 ≤ Pw * Qw := by
    rcases lt_or_eq_of_le hPw_nonneg with hPpos | hPzero
    · let t : ℝ := Rw / Pw
      have ht := hquad t
      have ht_eq : t ^ 2 * Pw - (2 * t) * Rw + Qw = Qw - Rw ^ 2 / Pw := by
        dsimp [t]
        field_simp [hPpos.ne']
        ring
      rw [ht_eq] at ht
      have hle : Rw ^ 2 / Pw ≤ Qw := by linarith
      rw [div_le_iff₀ hPpos] at hle
      simpa [mul_comm] using hle
    · have hPzero' : Pw = 0 := hPzero.symm
      have hRzero : Rw = 0 := by
        by_contra hRne
        let t : ℝ := (Qw + 1) / (2 * Rw)
        have ht := hquad t
        have htR : (2 * t) * Rw = Qw + 1 := by
          dsimp [t]
          field_simp [hRne]
        rw [hPzero', htR] at ht
        linarith
      rw [hRzero, hPzero']
      norm_num
  have hIA : (∫ X : Fin n → DataSpace d, (A X) ^ 2 ∂ν) =
      ∑ l : Fin p, ∑ k : Fin p,
        a l * varMatrix n P ts T l k * a k := by
    have hterm : ∀ q : Fin p × Fin p, Integrable
        (fun X : Fin n → DataSpace d =>
          (a q.1 * a q.2) *
            ((T X q.1 - ts q.1) * (T X q.2 - ts q.2))) ν := by
      intro q
      simpa [ν] using
        (hTvar ts htsΘ q.1 q.2).const_mul (a q.1 * a q.2)
    have hInt := integral_finset_sum
      (s := (Finset.univ : Finset (Fin p × Fin p)))
      (f := fun q X =>
        (a q.1 * a q.2) *
          ((T X q.1 - ts q.1) * (T X q.2 - ts q.2)))
      (fun q _ => hterm q)
    calc
      (∫ X : Fin n → DataSpace d, (A X) ^ 2 ∂ν)
          = ∫ X : Fin n → DataSpace d,
              ∑ q ∈ (Finset.univ : Finset (Fin p × Fin p)),
                (a q.1 * a q.2) *
                  ((T X q.1 - ts q.1) * (T X q.2 - ts q.2)) ∂ν := by
            apply integral_congr_ae
            filter_upwards with X
            simp [A, sq, Finset.sum_mul_sum, Fintype.sum_prod_type,
              mul_assoc, mul_comm, mul_left_comm]
      _ = ∑ q : Fin p × Fin p,
            ∫ X : Fin n → DataSpace d,
              (a q.1 * a q.2) *
                ((T X q.1 - ts q.1) * (T X q.2 - ts q.2)) ∂ν := hInt
      _ = ∑ q : Fin p × Fin p,
            (a q.1 * a q.2) * varMatrix n P ts T q.1 q.2 := by
            apply Finset.sum_congr rfl
            intro q _
            rw [integral_const_mul]
            rfl
      _ = ∑ l : Fin p, ∑ k : Fin p,
            a l * varMatrix n P ts T l k * a k := by
            rw [Fintype.sum_prod_type]
            simp [mul_assoc, mul_comm, mul_left_comm]
  have hIU : (∫ X : Fin n → DataSpace d,
      ∑ ic : Fin n × Fin d, (U ic X) ^ 2 ∂ν) =
      ∑ l : Fin p, ∑ k : Fin p,
        a l * senMatrix n P ts T l k * a k := by
    have hterm : ∀ q : Fin p × Fin p, Integrable
        (fun X : Fin n → DataSpace d =>
          (a q.1 * a q.2) *
            (∑ i : Fin n, ∑ c : Fin d,
              partialJac T i X q.1 c * partialJac T i X q.2 c)) ν := by
      intro q
      simpa [ν] using
        (hTsen ts htsΘ q.1 q.2).const_mul (a q.1 * a q.2)
    have hInt := integral_finset_sum
      (s := (Finset.univ : Finset (Fin p × Fin p)))
      (f := fun q X =>
        (a q.1 * a q.2) *
          (∑ i : Fin n, ∑ c : Fin d,
            partialJac T i X q.1 c * partialJac T i X q.2 c))
      (fun q _ => hterm q)
    have hnorm_eq : ∀ X : Fin n → DataSpace d,
        (∑ ic : Fin n × Fin d, (U ic X) ^ 2) =
          ∑ q : Fin p × Fin p,
            (a q.1 * a q.2) *
              (∑ i : Fin n, ∑ c : Fin d,
                partialJac T i X q.1 c * partialJac T i X q.2 c) := by
      intro X
      calc
        ∑ ic : Fin n × Fin d, (U ic X) ^ 2
            = ∑ i : Fin n, ∑ c : Fin d, ∑ l : Fin p, ∑ k : Fin p,
                (a l * partialJac T i X l c) *
                  (a k * partialJac T i X k c) := by
              simp [U, Fintype.sum_prod_type, sq, Finset.sum_mul_sum]
        _ = ∑ i : Fin n, ∑ l : Fin p, ∑ c : Fin d, ∑ k : Fin p,
                (a l * partialJac T i X l c) *
                  (a k * partialJac T i X k c) := by
              apply Finset.sum_congr rfl
              intro i _
              rw [Finset.sum_comm]
        _ = ∑ l : Fin p, ∑ i : Fin n, ∑ c : Fin d, ∑ k : Fin p,
                (a l * partialJac T i X l c) *
                  (a k * partialJac T i X k c) := by
              rw [Finset.sum_comm]
        _ = ∑ l : Fin p, ∑ i : Fin n, ∑ k : Fin p, ∑ c : Fin d,
                (a l * partialJac T i X l c) *
                  (a k * partialJac T i X k c) := by
              apply Finset.sum_congr rfl
              intro l _
              apply Finset.sum_congr rfl
              intro i _
              rw [Finset.sum_comm]
        _ = ∑ l : Fin p, ∑ k : Fin p, ∑ i : Fin n, ∑ c : Fin d,
                (a l * partialJac T i X l c) *
                  (a k * partialJac T i X k c) := by
              apply Finset.sum_congr rfl
              intro l _
              rw [Finset.sum_comm]
        _ = ∑ q : Fin p × Fin p,
              (a q.1 * a q.2) *
                (∑ i : Fin n, ∑ c : Fin d,
                  partialJac T i X q.1 c * partialJac T i X q.2 c) := by
              rw [Fintype.sum_prod_type]
              simp [Finset.mul_sum, Finset.sum_mul,
                mul_assoc, mul_comm, mul_left_comm]
    calc
      (∫ X : Fin n → DataSpace d,
          ∑ ic : Fin n × Fin d, (U ic X) ^ 2 ∂ν)
          = ∫ X : Fin n → DataSpace d,
              ∑ q ∈ (Finset.univ : Finset (Fin p × Fin p)),
                (a q.1 * a q.2) *
                  (∑ i : Fin n, ∑ c : Fin d,
                    partialJac T i X q.1 c * partialJac T i X q.2 c) ∂ν := by
            apply integral_congr_ae
            filter_upwards with X
            rw [hnorm_eq X]
      _ = ∑ q : Fin p × Fin p,
            ∫ X : Fin n → DataSpace d,
              (a q.1 * a q.2) *
                (∑ i : Fin n, ∑ c : Fin d,
                  partialJac T i X q.1 c * partialJac T i X q.2 c) ∂ν := hInt
      _ = ∑ q : Fin p × Fin p,
            (a q.1 * a q.2) * senMatrix n P ts T q.1 q.2 := by
            apply Finset.sum_congr rfl
            intro q _
            rw [integral_const_mul]
            rfl
      _ = ∑ l : Fin p, ∑ k : Fin p,
            a l * senMatrix n P ts T l k * a k := by
            rw [Fintype.sum_prod_type]
            simp [mul_assoc, mul_comm, mul_left_comm]
  have hPw_eq : Pw = ∑ l : Fin p, ∑ k : Fin p,
      a l * (lam * varMatrix n P ts T l k + (1 - lam) * senMatrix n P ts T l k) * a k := by
    have hPw_split : Pw =
        lam * (∫ X : Fin n → DataSpace d, (A X) ^ 2 ∂ν) +
          (1 - lam) * (∫ X : Fin n → DataSpace d,
            ∑ ic : Fin n × Fin d, (U ic X) ^ 2 ∂ν) := by
      rw [hPw_def]
      change (∫ X : Fin n → DataSpace d,
        lam * (A X) ^ 2 +
          (1 - lam) * ∑ ic : Fin n × Fin d, (U ic X) ^ 2 ∂ν) = _
      rw [integral_add (hA2.const_mul lam) (hU2.const_mul (1 - lam))]
      rw [integral_const_mul, integral_const_mul]
    rw [hPw_split, hIA, hIU]
    have halg :
        lam * (∑ l : Fin p, ∑ k : Fin p,
            a l * varMatrix n P ts T l k * a k) +
          (1 - lam) * (∑ l : Fin p, ∑ k : Fin p,
            a l * senMatrix n P ts T l k * a k) =
        ∑ l : Fin p, ∑ k : Fin p,
          a l * (lam * varMatrix n P ts T l k +
            (1 - lam) * senMatrix n P ts T l k) * a k := by
      simp_rw [Finset.mul_sum]
      simp_rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro k _
      ring
    exact halg
  have hgmean : (∫ y : DataSpace d, g y ∂(P ts)) = 0 := by
    rw [hg_def]
    simpa [ts] using hsc
  haveI : IsProbabilityMeasure (P ts) := hprobTs
  have hprod := pi_product_sum_integrals_afce2c81 d n hn (P ts) g v hg_meas hg2 hgmean hv
  have hIB_prod : (∫ X : Fin n → DataSpace d, (B X) ^ 2 ∂ν) =
      (n : ℝ) * (∫ y : DataSpace d, (g y) ^ 2 ∂(P ts)) := by
    simpa [ν, prodMeasure, hB_eq] using hprod.1
  have hg2_int : (∫ y : DataSpace d, (g y) ^ 2 ∂(P ts)) =
      ∑ l : Fin p, ∑ k : Fin p,
        b l * sourceTerm P φ ts l k * b k := by
    have hterm : ∀ q : Fin p × Fin p, Integrable
        (fun y : DataSpace d =>
          (b q.1 * b q.2) * (φ ts q.1 y * φ ts q.2 y)) (P ts) := by
      intro q
      simpa [mul_assoc] using
        (hint1 ts htsΘ q.1 q.2).const_mul (b q.1 * b q.2)
    have hInt := integral_finset_sum
      (s := (Finset.univ : Finset (Fin p × Fin p)))
      (f := fun q y =>
        (b q.1 * b q.2) * (φ ts q.1 y * φ ts q.2 y))
      (fun q _ => hterm q)
    calc
      (∫ y : DataSpace d, (g y) ^ 2 ∂(P ts))
          = ∫ y : DataSpace d,
              ∑ q ∈ (Finset.univ : Finset (Fin p × Fin p)),
                (b q.1 * b q.2) * (φ ts q.1 y * φ ts q.2 y) ∂(P ts) := by
            apply integral_congr_ae
            filter_upwards with y
            simp [hg_def, sq, Finset.sum_mul_sum, Fintype.sum_prod_type,
              mul_assoc, mul_comm, mul_left_comm]
      _ = ∑ q : Fin p × Fin p,
            ∫ y : DataSpace d,
              (b q.1 * b q.2) * (φ ts q.1 y * φ ts q.2 y) ∂(P ts) := hInt
      _ = ∑ q : Fin p × Fin p,
            (b q.1 * b q.2) * (∫ y : DataSpace d,
              φ ts q.1 y * φ ts q.2 y ∂(P ts)) := by
            apply Finset.sum_congr rfl
            intro q _
            rw [integral_const_mul]
      _ = ∑ l : Fin p, ∑ k : Fin p,
            b l * sourceTerm P φ ts l k * b k := by
            rw [Fintype.sum_prod_type]
            simp [sourceTerm, mul_assoc, mul_comm, mul_left_comm]
  have hIB : (∫ X : Fin n → DataSpace d, (B X) ^ 2 ∂ν) =
      (n : ℝ) * ∑ l : Fin p, ∑ k : Fin p,
        b l * sourceTerm P φ ts l k * b k := by
    rw [hIB_prod, hg2_int]
  have hVsumeq : ∀ X : Fin n → DataSpace d,
      (∑ ic : Fin n × Fin d, (V ic X) ^ 2) = ∑ i : Fin n, v (X i) := by
    intro X
    simp [V, hv_def, Fintype.sum_prod_type]
  have hIV_prod : (∫ X : Fin n → DataSpace d,
      ∑ ic : Fin n × Fin d, (V ic X) ^ 2 ∂ν) =
      (n : ℝ) * (∫ y : DataSpace d, v y ∂(P ts)) := by
    calc
      (∫ X : Fin n → DataSpace d,
          ∑ ic : Fin n × Fin d, (V ic X) ^ 2 ∂ν)
          = ∫ X : Fin n → DataSpace d, ∑ i : Fin n, v (X i) ∂ν := by
            apply integral_congr_ae
            filter_upwards with X
            rw [hVsumeq X]
      _ = (n : ℝ) * (∫ y : DataSpace d, v y ∂(P ts)) := by
            simpa [ν, prodMeasure] using hprod.2
  have hv_int : (∫ y : DataSpace d, v y ∂(P ts)) =
      ∑ l : Fin p, ∑ k : Fin p,
        b l * transportTerm P φ ts l k * b k := by
    have hterm : ∀ q : Fin p × Fin p, Integrable
        (fun y : DataSpace d =>
          (b q.1 * b q.2) *
            gradInner (hkRep (P ts) (φ ts q.1))
              (hkRep (P ts) (φ ts q.2)) y) (P ts) := by
      intro q
      simpa [mul_assoc] using
        (hint2 ts htsΘ q.1 q.2).const_mul (b q.1 * b q.2)
    have hInt := integral_finset_sum
      (s := (Finset.univ : Finset (Fin p × Fin p)))
      (f := fun q y =>
        (b q.1 * b q.2) *
          gradInner (hkRep (P ts) (φ ts q.1))
            (hkRep (P ts) (φ ts q.2)) y)
      (fun q _ => hterm q)
    have hveq : ∀ y : DataSpace d,
        v y = ∑ q ∈ (Finset.univ : Finset (Fin p × Fin p)),
          (b q.1 * b q.2) *
            gradInner (hkRep (P ts) (φ ts q.1))
              (hkRep (P ts) (φ ts q.2)) y := by
      intro y
      calc
        v y = ∑ c : Fin d, ∑ k : Fin p, ∑ l : Fin p,
              (b k * pderiv (hkRep (P ts) (φ ts k)) y c) *
                (b l * pderiv (hkRep (P ts) (φ ts l)) y c) := by
              simp [hv_def, sq, Finset.sum_mul_sum]
        _ = ∑ k : Fin p, ∑ c : Fin d, ∑ l : Fin p,
              (b k * pderiv (hkRep (P ts) (φ ts k)) y c) *
                (b l * pderiv (hkRep (P ts) (φ ts l)) y c) := by
              rw [Finset.sum_comm]
        _ = ∑ k : Fin p, ∑ l : Fin p, ∑ c : Fin d,
              (b k * pderiv (hkRep (P ts) (φ ts k)) y c) *
                (b l * pderiv (hkRep (P ts) (φ ts l)) y c) := by
              apply Finset.sum_congr rfl
              intro k _
              rw [Finset.sum_comm]
        _ = ∑ q ∈ (Finset.univ : Finset (Fin p × Fin p)),
              (b q.1 * b q.2) *
                gradInner (hkRep (P ts) (φ ts q.1))
                  (hkRep (P ts) (φ ts q.2)) y := by
              rw [Fintype.sum_prod_type]
              simp [gradInner, Finset.mul_sum, Finset.sum_mul,
                mul_assoc, mul_comm, mul_left_comm]
    calc
      (∫ y : DataSpace d, v y ∂(P ts))
          = ∫ y : DataSpace d,
              ∑ q ∈ (Finset.univ : Finset (Fin p × Fin p)),
                (b q.1 * b q.2) *
                  gradInner (hkRep (P ts) (φ ts q.1))
                    (hkRep (P ts) (φ ts q.2)) y ∂(P ts) := by
            apply integral_congr_ae
            filter_upwards with y
            rw [hveq y]
      _ = ∑ q : Fin p × Fin p,
            ∫ y : DataSpace d,
              (b q.1 * b q.2) *
                gradInner (hkRep (P ts) (φ ts q.1))
                  (hkRep (P ts) (φ ts q.2)) y ∂(P ts) := hInt
      _ = ∑ q : Fin p × Fin p,
            (b q.1 * b q.2) *
              (∫ y : DataSpace d,
                gradInner (hkRep (P ts) (φ ts q.1))
                  (hkRep (P ts) (φ ts q.2)) y ∂(P ts)) := by
            apply Finset.sum_congr rfl
            intro q _
            rw [integral_const_mul]
      _ = ∑ l : Fin p, ∑ k : Fin p,
            b l * transportTerm P φ ts l k * b k := by
            rw [Fintype.sum_prod_type]
            simp [transportTerm, mul_assoc, mul_comm, mul_left_comm]
  have hIV : (∫ X : Fin n → DataSpace d,
      ∑ ic : Fin n × Fin d, (V ic X) ^ 2 ∂ν) =
      (n : ℝ) * ∑ l : Fin p, ∑ k : Fin p,
        b l * transportTerm P φ ts l k * b k := by
    rw [hIV_prod, hv_int]
  have hQ_split : Qw =
      lam * (∫ X : Fin n → DataSpace d, (B X) ^ 2 ∂ν) +
        (1 - lam) * (∫ X : Fin n → DataSpace d,
          ∑ ic : Fin n × Fin d, (V ic X) ^ 2 ∂ν) := by
    rw [hQw_def]
    change (∫ X : Fin n → DataSpace d,
      lam * (B X) ^ 2 +
        (1 - lam) * ∑ ic : Fin n × Fin d, (V ic X) ^ 2 ∂ν) = _
    rw [integral_add (hB2.const_mul lam) (hV2.const_mul (1 - lam))]
    rw [integral_const_mul, integral_const_mul]
  have hQw_eq : Qw =
      (n : ℝ) * ∑ l : Fin p, ∑ k : Fin p,
        b l * infoMatrix lam P φ ts l k * b k := by
    rw [hQ_split, hIB, hIV]
    have hfactor :
        lam * ((n : ℝ) * (∑ l : Fin p, ∑ k : Fin p,
            b l * sourceTerm P φ ts l k * b k)) +
          (1 - lam) * ((n : ℝ) * (∑ l : Fin p, ∑ k : Fin p,
            b l * transportTerm P φ ts l k * b k)) =
        (n : ℝ) * (lam * (∑ l : Fin p, ∑ k : Fin p,
            b l * sourceTerm P φ ts l k * b k) +
          (1 - lam) * (∑ l : Fin p, ∑ k : Fin p,
            b l * transportTerm P φ ts l k * b k)) := by
      ring
    rw [hfactor]
    congr 1
    have halg :
        lam * (∑ l : Fin p, ∑ k : Fin p,
            b l * sourceTerm P φ ts l k * b k) +
          (1 - lam) * (∑ l : Fin p, ∑ k : Fin p,
            b l * transportTerm P φ ts l k * b k) =
        ∑ l : Fin p, ∑ k : Fin p,
          b l * (lam * sourceTerm P φ ts l k +
            (1 - lam) * transportTerm P φ ts l k) * b k := by
      simp_rw [Finset.mul_sum]
      simp_rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro k _
      ring
    calc
      lam * (∑ l : Fin p, ∑ k : Fin p,
          b l * sourceTerm P φ ts l k * b k) +
        (1 - lam) * (∑ l : Fin p, ∑ k : Fin p,
          b l * transportTerm P φ ts l k * b k)
          = ∑ l : Fin p, ∑ k : Fin p,
              b l * (lam * sourceTerm P φ ts l k +
                (1 - lam) * transportTerm P φ ts l k) * b k := halg
      _ = ∑ l : Fin p, ∑ k : Fin p,
            b l * infoMatrix lam P φ ts l k * b k := by
            apply Finset.sum_congr rfl
            intro l _
            apply Finset.sum_congr rfl
            intro k _
            simp [infoMatrix]
  have hRw_eq : Rw =
      lam * (∫ X : Fin n → DataSpace d, A X * B X ∂ν) +
        (1 - lam) * (∫ X : Fin n → DataSpace d,
          ∑ ic : Fin n × Fin d, U ic X * V ic X ∂ν) := by
    rw [hRw_def]
    change (∫ X : Fin n → DataSpace d,
      lam * (A X * B X) +
        (1 - lam) * ∑ ic : Fin n × Fin d, U ic X * V ic X ∂ν) = _
    rw [integral_add (hAB.const_mul lam) (hUV.const_mul (1 - lam))]
    rw [integral_const_mul, integral_const_mul]
  have hmoment_eq : (∑ l : Fin p, a l * b l) = Rw :=
    hsp'.trans hRw_eq.symm
  rw [hmoment_eq]
  simpa [hPw_eq, hQw_eq] using hcs
  /- @proof-region region.target-node.session.ac0ba81df0c6e411 end -/

end Statlib.Imported

