import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_1176363309_568cc16d_7fed0ed7
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_1292355002_04a03b6e_3f619276
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_2375902559_1979b8df_f2bb97a4
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_3655743918_86fb9717_9c3358a6
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_788868173_d3fce9fe_c0b1e79b
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ExternalNodes.Node_8f828e01885845598419

namespace PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4


open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.DiffSign then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.DiffSign))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SSNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SSNN))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_3513597306_9733da31 : ∀ (d : ℕ) (hd : 1 ≤ d) (s : ℝ) (hs : 0 < s)
    (f : (Fin d → ℝ) → ℝ) (hf : InHolderBall d s f)
    (beta : Fin d → ℝ)
    (hbeta_nonneg : ∀ k, 0 ≤ beta k)
    (hbeta_le_two : ∀ k, beta k ≤ 2)
    (hbeta_sum_gt : 2 < ∑ k, beta k)
    (hbeta_sum_lt : (∑ k, beta k) < s)
    (h : Fin d → ℝ)
    (hh_pos : ∀ k, 0 < h k)
    (hh_le_one : ∀ k, h k ≤ 1)
    (x0 : Fin d → ℝ)
    (hx0_lower : ∀ k, h k / 2 ≤ x0 k)
    (hx0_upper : ∀ k, x0 k ≤ 1 - h k / 2),
    |∑ ν : Fin d → DiffSign,
        (∏ k, DiffSign.weight (ν k)) *
          f (fun k => x0 k +
            (match ν k with
              | DiffSign.neg => (-1 : ℝ)
              | DiffSign.zero => (0 : ℝ)
              | DiffSign.pos => (1 : ℝ)) * (h k / 2))|
      ≤ (2 : ℝ) ^ d * ∏ k, (h k) ^ (beta k) := by
  /- @proof-region region.target-node.session.2e596f07544cdf00 begin -/
  intro d hd s hs f hf beta hbeta_nonneg hbeta_le_two hbeta_sum_gt hbeta_sum_lt h hh_pos
    hh_le_one x0 hx0_lower hx0_upper
  obtain ⟨hP1, hP2, hP3⟩ := hf
  have hhalf_pos : ∀ k, 0 < h k / 2 := fun k => by linarith [hh_pos k]
  have hceil_pos : (0 : ℤ) < Int.ceil s := Int.ceil_pos.mpr hs
  have hord_int : ((holderOrder s : ℕ) : ℤ) = Int.ceil s - 1 := by
    rw [holderOrder]
    exact Int.toNat_of_nonneg (by omega)
  have hord_real : ((holderOrder s : ℕ) : ℝ) = (Int.ceil s : ℝ) - 1 := by
    rw [← Int.cast_natCast, hord_int]
    push_cast
    ring
  have htwo_lt_s : (2 : ℝ) < s := lt_trans hbeta_sum_gt hbeta_sum_lt
  have hn_two : 2 ≤ holderOrder s := by
    have h2 : (2 : ℝ) < s := lt_trans hbeta_sum_gt hbeta_sum_lt
    have hc : s ≤ (Int.ceil s : ℝ) := Int.le_ceil s
    have h : (2 : ℝ) < ((holderOrder s : ℕ) : ℝ) + 1 := by
      rw [hord_real]; linarith
    have h1 : (1 : ℝ) < ((holderOrder s : ℕ) : ℝ) := by linarith
    have h1' : 1 < holderOrder s := by exact_mod_cast h1
    omega
  have hpoint : ∀ (w : Fin d → ℕ) (x : Fin d → ℝ), x ∈ unitCube d →
      (∑ k, w k) ≤ holderOrder s → |partialDeriv w f x| ≤ 1 := by
    intro w x hx hw
    have h2 : ENNReal.ofReal |partialDeriv w f x| ≤ cubeSup d (partialDeriv w f) := by
      rw [cubeSup]
      exact le_iSup (fun y : ↥(unitCube d) => ENNReal.ofReal |partialDeriv w f y|) ⟨x, hx⟩
    have h1 : ENNReal.ofReal |partialDeriv w f x| ≤ 1 := le_trans h2 (hP2 w hw)
    have h3 := ENNReal.toReal_mono (by simp : (1 : ENNReal) ≠ ⊤) h1
    rwa [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_one] at h3
  have hvertex_mem : ∀ ν : Fin d → DiffSign,
      (fun k => x0 k + (match ν k with
        | DiffSign.neg => (-1 : ℝ)
        | DiffSign.zero => (0 : ℝ)
        | DiffSign.pos => (1 : ℝ)) * (h k / 2)) ∈ unitCube d := by
    intro ν
    simp only [unitCube, Set.mem_setOf_eq]
    intro k
    have h1 := hx0_lower k
    have h2 := hx0_upper k
    have h3 := hhalf_pos k
    cases hv : ν k
    · show x0 k + (-1 : ℝ) * (h k / 2) ∈ Set.Icc (0 : ℝ) 1
      rw [Set.mem_Icc]; constructor <;> nlinarith
    · show x0 k + (0 : ℝ) * (h k / 2) ∈ Set.Icc (0 : ℝ) 1
      rw [Set.mem_Icc]; constructor <;> nlinarith
    · show x0 k + (1 : ℝ) * (h k / 2) ∈ Set.Icc (0 : ℝ) 1
      rw [Set.mem_Icc]; constructor <;> nlinarith
  have huniv : (Finset.univ : Finset DiffSign) = {DiffSign.neg, DiffSign.zero, DiffSign.pos} := by
    ext z
    cases z <;> simp
  have hweight_sum : (∑ z : DiffSign, |DiffSign.weight z|) = 2 := by
    rw [huniv]
    simp [DiffSign.weight]
    norm_num
  have hpi : ∀ (g : Fin d → DiffSign → ℝ),
      (∑ ν : Fin d → DiffSign, ∏ k, g k (ν k)) = ∏ k, ∑ z, g k z := by
    intro g
    have h := Finset.prod_univ_sum (κ := fun _ : Fin d => DiffSign)
      (fun _ : Fin d => (Finset.univ : Finset DiffSign)) g
    simpa using h.symm


  have hpow_le_one : ∀ k, (h k) ^ (beta k) ≤ 1 := by
    intro k
    have hle := Real.rpow_le_rpow (le_of_lt (hh_pos k)) (hh_le_one k) (hbeta_nonneg k)
    rwa [Real.one_rpow] at hle
  have hpow_antitone : ∀ (k : Fin d) (u v : ℝ), u ≤ v → (h k) ^ v ≤ (h k) ^ u := by
    intro k u v huv
    have h0 : 0 < h k := hh_pos k
    have h1 : h k ≤ 1 := hh_le_one k
    rw [Real.rpow_def_of_pos h0, Real.rpow_def_of_pos h0]
    apply Real.exp_le_exp.mpr
    have hlog : Real.log (h k) ≤ 0 := Real.log_nonpos (le_of_lt h0) h1
    nlinarith
  have hseg_keep : ∀ (y : Fin d → ℝ) (S : Finset (Fin d)), y ∈ unitCube d →
      (∀ j ∈ S, h j / 2 ≤ y j ∧ y j ≤ 1 - h j / 2) →
      ∀ (k : Fin d), k ∉ S → h k / 2 ≤ y k → y k ≤ 1 - h k / 2 →
      ∀ (t : ℝ), |t| ≤ h k / 2 →
      (fun j => if j = k then y j + t else y j) ∈ unitCube d ∧
        (∀ j ∈ S, h j / 2 ≤ (if j = k then y j + t else y j) ∧
                 (if j = k then y j + t else y j) ≤ 1 - h j / 2) := by
    intro y S hyc hyS k hkS hk1 hk2 t ht
    have ht1 : -(h k / 2) ≤ t := (abs_le.mp ht).1
    have ht2 : t ≤ h k / 2 := (abs_le.mp ht).2
    constructor
    · simp only [unitCube, Set.mem_setOf_eq]
      intro j
      show (if j = k then y j + t else y j) ∈ Set.Icc (0 : ℝ) 1
      by_cases hjk : j = k
      · rw [if_pos hjk, Set.mem_Icc]
        have h1 : h j / 2 ≤ y j := hjk ▸ hk1
        have h2 : y j ≤ 1 - h j / 2 := hjk ▸ hk2
        have ht1' : -(h j / 2) ≤ t := hjk ▸ ht1
        have ht2' : t ≤ h j / 2 := hjk ▸ ht2
        constructor <;> linarith
      · simp only [if_neg hjk]
        exact hyc j
    · intro j hjS
      have hjk : j ≠ k := fun h => hkS (h ▸ hjS)
      simp only [if_neg hjk]
      exact hyS j hjS
  have hpow_pos : ∀ (k : Fin d) (x : ℝ), 0 < (h k) ^ x := by
    intro k x
    rw [Real.rpow_def_of_pos (hh_pos k)]
    positivity

  have hrpow_pos : ∀ (x c : ℝ), 0 < x → 0 < x ^ c := by
    intro x c hx
    rw [Real.rpow_def_of_pos hx]
    positivity
  have hprod_rpow : ∀ (f : Fin d → ℝ) (c : ℝ), (∀ k, 0 ≤ f k) →
      (∏ k, f k) ^ c = ∏ k, (f k) ^ c := by
    intro f c hf
    have key : ∀ (s : Finset (Fin d)), (∏ k ∈ s, f k) ^ c = ∏ k ∈ s, (f k) ^ c := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha,
            Real.mul_rpow (hf a) (Finset.prod_nonneg (fun k _ => hf k)), ih]
    simpa using key Finset.univ
  have hgeom : ∀ (u v θ : ℝ), 0 < u → 0 < v → 0 ≤ θ → θ ≤ 1 →
      min u v ≤ u ^ (1 - θ) * v ^ θ := by
    intro u v θ hu hv hθ hθ1
    have hsplit_u : u ^ (1 - θ) * u ^ θ = u := by
      rw [← Real.rpow_add hu, show 1 - θ + θ = 1 by ring, Real.rpow_one]
    have hsplit_v : v ^ (1 - θ) * v ^ θ = v := by
      rw [← Real.rpow_add hv, show 1 - θ + θ = 1 by ring, Real.rpow_one]
    rcases le_total u v with huv | huv
    · rw [min_eq_left huv]
      calc u = u ^ (1 - θ) * u ^ θ := hsplit_u.symm
        _ ≤ u ^ (1 - θ) * v ^ θ := by
            refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (hrpow_pos u (1 - θ) hu))
            exact Real.rpow_le_rpow (le_of_lt hu) huv hθ
    · rw [min_eq_right huv]
      calc v = v ^ (1 - θ) * v ^ θ := hsplit_v.symm
        _ ≤ u ^ (1 - θ) * v ^ θ := by
            refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (hrpow_pos v θ hv))
            exact Real.rpow_le_rpow (le_of_lt hv) huv (by linarith : (0 : ℝ) ≤ 1 - θ)
  have hinterp : ∀ (A B X : ℝ) (al lam : Fin d → ℝ) (θ : ℝ),
      0 < A → 0 < B → 0 ≤ θ → θ ≤ 1 →
      |X| ≤ A * ∏ k, (h k) ^ (al k) →
      |X| ≤ B * ∏ k, (h k) ^ (lam k) →
      |X| ≤ A ^ (1 - θ) * B ^ θ *
        ∏ k, (h k) ^ ((1 - θ) * al k + θ * lam k) := by
    intro A B X al lam θ hA hB hθ hθ1 h1 h2
    have hP : 0 < ∏ k, (h k) ^ (al k) := Finset.prod_pos (fun k _ => hpow_pos k (al k))
    have hQ : 0 < ∏ k, (h k) ^ (lam k) := Finset.prod_pos (fun k _ => hpow_pos k (lam k))
    have hident : (∏ k, (h k) ^ (al k)) ^ (1 - θ) * (∏ k, (h k) ^ (lam k)) ^ θ
        = ∏ k, (h k) ^ ((1 - θ) * al k + θ * lam k) := by
      have hA1 : (∏ k, (h k) ^ (al k)) ^ (1 - θ) = ∏ k, (h k) ^ (al k * (1 - θ)) := by
        rw [hprod_rpow (fun k => (h k) ^ (al k)) (1 - θ)
          (fun k => le_of_lt (hpow_pos k (al k)))]
        exact Finset.prod_congr rfl
          (fun k _ => (Real.rpow_mul (le_of_lt (hh_pos k)) (al k) (1 - θ)).symm)
      have hA2 : (∏ k, (h k) ^ (lam k)) ^ θ = ∏ k, (h k) ^ (lam k * θ) := by
        rw [hprod_rpow (fun k => (h k) ^ (lam k)) θ
          (fun k => le_of_lt (hpow_pos k (lam k)))]
        exact Finset.prod_congr rfl
          (fun k _ => (Real.rpow_mul (le_of_lt (hh_pos k)) (lam k) θ).symm)
      rw [hA1, hA2, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun k _ => by
        rw [← Real.rpow_add (hh_pos k)]
        congr 1
        ring)
    have hspace : |X| ≤
        min (A * ∏ k, (h k) ^ (al k)) (B * ∏ k, (h k) ^ (lam k)) := le_min h1 h2
    have hgm : min (A * ∏ k, (h k) ^ (al k)) (B * ∏ k, (h k) ^ (lam k))
        ≤ (A * ∏ k, (h k) ^ (al k)) ^ (1 - θ) *
          (B * ∏ k, (h k) ^ (lam k)) ^ θ :=
      hgeom _ _ θ (mul_pos hA hP) (mul_pos hB hQ) hθ hθ1
    have hexp : (A * ∏ k, (h k) ^ (al k)) ^ (1 - θ) *
          (B * ∏ k, (h k) ^ (lam k)) ^ θ
        = A ^ (1 - θ) * B ^ θ * (∏ k, (h k) ^ ((1 - θ) * al k + θ * lam k)) := by
      rw [Real.mul_rpow (le_of_lt hA) (le_of_lt hP),
        Real.mul_rpow (le_of_lt hB) (le_of_lt hQ), ← hident]
      ring
    exact le_trans (le_trans hspace hgm) (le_of_eq hexp)

  have hinterp2 : ∀ (X c : ℝ) (al lam : Fin d → ℝ) (θ : ℝ),
      0 < c → 0 ≤ θ → θ ≤ 1 →
      |X| ≤ c * ∏ k, (h k) ^ (al k) →
      |X| ≤ c * ∏ k, (h k) ^ (lam k) →
      |X| ≤ c * ∏ k, (h k) ^ ((1 - θ) * al k + θ * lam k) := by
    intro X c al lam θ hc hθ hθ1 h1 h2
    have hmain := hinterp c c X al lam θ hc hc hθ hθ1 h1 h2
    have hcc : c ^ (1 - θ) * c ^ θ = c := by
      rw [← Real.rpow_add hc, show 1 - θ + θ = 1 by ring, Real.rpow_one]
    rwa [hcc] at hmain

  have hweight_split : ∀ (ν : Fin d → DiffSign) (k : Fin d),
      (∏ j, DiffSign.weight (ν j))
        = DiffSign.weight (ν k) * ∏ j, (if j = k then 1 else DiffSign.weight (ν j)) := by
    intro ν k
    have hpt : ∀ j : Fin d, DiffSign.weight (ν j)
        = (if j = k then DiffSign.weight (ν j) else 1) *
            (if j = k then 1 else DiffSign.weight (ν j)) := by
      intro j
      by_cases hj : j = k <;> simp [hj]
    rw [Finset.prod_congr rfl (fun j _ => hpt j), Finset.prod_mul_distrib]
    have hone : (∏ j : Fin d, if j = k then DiffSign.weight (ν j) else 1)
        = DiffSign.weight (ν k) := by
      have h := Finset.prod_ite_eq' (Finset.univ : Finset (Fin d)) k
        (fun j => DiffSign.weight (ν j))
      simpa using h
    rw [hone]
  have hWinv : ∀ (ν : Fin d → DiffSign) (k : Fin d) (z : DiffSign),
      (∏ j, (if j = k then 1 else DiffSign.weight (Function.update ν k z j)))
        = ∏ j, (if j = k then 1 else DiffSign.weight (ν j)) := by
    intro ν k z
    refine Finset.prod_congr rfl ?_
    intro j _
    by_cases hj : j = k <;> simp [hj]

  have hsplit_z : ∀ (k : Fin d) (A : (Fin d → DiffSign) → ℝ),
      (∑ ν : Fin d → DiffSign, A ν)
        = ∑ z : DiffSign,
            ∑ μ ∈ (Finset.univ.filter (fun μ : Fin d → DiffSign => μ k = DiffSign.zero)),
              A (Function.update μ k z) := by
    intro k A
    refine Eq.trans (b := ∑ x ∈ (Finset.univ : Finset DiffSign).product
        (Finset.univ.filter (fun μ : Fin d → DiffSign => μ k = DiffSign.zero)),
        A (Function.update x.2 k x.1)) ?_ ?_
    · exact Finset.sum_nbij (fun ν : Fin d → DiffSign => (ν k, Function.update ν k DiffSign.zero))
        (by
          intro ν _
          simp)
        (by
          intro ν _ ν' _ hh
          have h1 : ν k = ν' k := congrArg Prod.fst hh
          have h2 : Function.update ν k DiffSign.zero
              = Function.update ν' k DiffSign.zero := congrArg Prod.snd hh
          funext j
          by_cases hj : j = k
          · subst hj
            exact h1
          · have hj' := congrFun h2 j
            simpa [hj] using hj')
        (by
          rintro ⟨z, μ⟩ hx
          have hxμ : μ k = DiffSign.zero := by simpa using hx
          refine ⟨Function.update μ k z, ?_, ?_⟩
          · simp
          · refine Prod.ext ?_ ?_
            · simp
            · funext j
              by_cases hj : j = k
              · subst hj
                simpa using hxμ.symm
              · simp [hj])
        (by
          intro ν _
          congr 1
          funext j
          by_cases hj : j = k
          · subst hj
            simp
          · simp [hj])
    · simp [Finset.sum_product]

  have hvertex_shift_gen : ∀ (y : Fin d → ℝ) (ν : Fin d → DiffSign) (k : Fin d)
      (z : DiffSign),
      (fun j => y j + (match Function.update ν k z j with
        | DiffSign.neg => (-1 : ℝ)
        | DiffSign.zero => (0 : ℝ)
        | DiffSign.pos => (1 : ℝ)) * (h j / 2))
      = fun j => if j = k then y j + (match z with
          | DiffSign.neg => (-1 : ℝ)
          | DiffSign.zero => (0 : ℝ)
          | DiffSign.pos => (1 : ℝ)) * (h j / 2)
        else y j + (match ν j with
          | DiffSign.neg => (-1 : ℝ)
          | DiffSign.zero => (0 : ℝ)
          | DiffSign.pos => (1 : ℝ)) * (h j / 2) := by
    intro y ν k z
    funext j
    by_cases hj : j = k
    · subst hj
      cases z <;> simp
    · simp [hj]
  have hfactor_gen : ∀ (g : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) (k : Fin d) (Phi : ℝ → ℝ),
      (∀ t : ℝ, Phi t =
        ∑ μ ∈ (Finset.univ.filter (fun μ : Fin d → DiffSign => μ k = DiffSign.zero)),
          (∏ j, (if j = k then (1 : ℝ) else DiffSign.weight (μ j))) *
            g (fun j => if j = k then y j + t
              else y j + (match μ j with
                | DiffSign.neg => (-1 : ℝ)
                | DiffSign.zero => (0 : ℝ)
                | DiffSign.pos => (1 : ℝ)) * (h j / 2))) →
      (∑ ν : Fin d → DiffSign,
        (∏ j, DiffSign.weight (ν j)) *
          g (fun j => y j + (match ν j with
            | DiffSign.neg => (-1 : ℝ)
            | DiffSign.zero => (0 : ℝ)
            | DiffSign.pos => (1 : ℝ)) * (h j / 2)))
        = Phi 0 - (1 / 2) * Phi (-(h k / 2)) - (1 / 2) * Phi (h k / 2) := by
    intro g y k Phi hPhi
    have hsh : ∀ (z : DiffSign) (μ : Fin d → DiffSign),
        (fun j => y j + (match Function.update μ k z j with
          | DiffSign.neg => (-1 : ℝ)
          | DiffSign.zero => (0 : ℝ)
          | DiffSign.pos => (1 : ℝ)) * (h j / 2))
        = fun j => if j = k then y j + (match z with
              | DiffSign.neg => (-1 : ℝ)
              | DiffSign.zero => (0 : ℝ)
              | DiffSign.pos => (1 : ℝ)) * (h k / 2)
          else y j + (match μ j with
              | DiffSign.neg => (-1 : ℝ)
              | DiffSign.zero => (0 : ℝ)
              | DiffSign.pos => (1 : ℝ)) * (h j / 2) := by
      intro z μ
      rw [hvertex_shift_gen y μ k z]
      funext j
      by_cases hj : j = k
      · subst hj
        simp
      · simp [hj]
    have hstep : ∀ z : DiffSign,
        (∑ μ ∈ (Finset.univ.filter (fun μ : Fin d → DiffSign => μ k = DiffSign.zero)),
          (∏ j, DiffSign.weight (Function.update μ k z j)) *
            g (fun j => y j + (match Function.update μ k z j with
              | DiffSign.neg => (-1 : ℝ)
              | DiffSign.zero => (0 : ℝ)
              | DiffSign.pos => (1 : ℝ)) * (h j / 2)))
        = DiffSign.weight z * Phi ((match z with
              | DiffSign.neg => (-1 : ℝ)
              | DiffSign.zero => (0 : ℝ)
              | DiffSign.pos => (1 : ℝ)) * (h k / 2)) := by
      intro z
      have hterm : ∀ μ ∈ (Finset.univ.filter (fun μ : Fin d → DiffSign => μ k = DiffSign.zero)),
          (∏ j, DiffSign.weight (Function.update μ k z j)) *
            g (fun j => y j + (match Function.update μ k z j with
              | DiffSign.neg => (-1 : ℝ)
              | DiffSign.zero => (0 : ℝ)
              | DiffSign.pos => (1 : ℝ)) * (h j / 2))
          = DiffSign.weight z *
            ((∏ j, (if j = k then (1 : ℝ) else DiffSign.weight (μ j))) *
              g (fun j => if j = k then y j + (match z with
                  | DiffSign.neg => (-1 : ℝ)
                  | DiffSign.zero => (0 : ℝ)
                  | DiffSign.pos => (1 : ℝ)) * (h k / 2)
                else y j + (match μ j with
                  | DiffSign.neg => (-1 : ℝ)
                  | DiffSign.zero => (0 : ℝ)
                  | DiffSign.pos => (1 : ℝ)) * (h j / 2))) := by
        intro μ _
        have hk : (Function.update μ k z) k = z := by simp
        rw [hweight_split (Function.update μ k z) k, hWinv μ k z, hsh z μ, hk, mul_assoc]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hPhi]
    have he1 : (-1 : ℝ) * (h k / 2) = -(h k / 2) := by ring
    have he2 : (0 : ℝ) * (h k / 2) = 0 := by ring
    have he3 : (1 : ℝ) * (h k / 2) = h k / 2 := by ring
    rw [hsplit_z k (fun ν => (∏ j, DiffSign.weight (ν j)) *
      g (fun j => y j + (match ν j with
        | DiffSign.neg => (-1 : ℝ)
        | DiffSign.zero => (0 : ℝ)
        | DiffSign.pos => (1 : ℝ)) * (h j / 2)))]
    rw [Finset.sum_congr rfl (fun z _ => hstep z)]
    rw [huniv]
    simp [DiffSign.weight, he1, he2, he3]
    ring



  have hsplit_zS_aux : True := trivial
  have hsplit_zS : ∀ (S : Finset (Fin d)) (k : Fin d), k ∉ S →
      ∀ (A : (Fin d → DiffSign) → ℝ),
      (∑ ν ∈ (Finset.univ.filter (fun ν : Fin d → DiffSign => ∀ j ∈ S, ν j = DiffSign.zero)),
        A ν)
        = ∑ z : DiffSign,
            ∑ μ ∈ (Finset.univ.filter (fun μ : Fin d → DiffSign =>
                ∀ j ∈ S ∪ {k}, μ j = DiffSign.zero)),
              A (Function.update μ k z) := by
    intro S k hkS A
    refine Eq.trans (b := ∑ x ∈ (Finset.univ : Finset DiffSign).product
        (Finset.univ.filter (fun μ : Fin d → DiffSign => ∀ j ∈ S ∪ {k}, μ j = DiffSign.zero)),
        A (Function.update x.2 k x.1)) ?_ ?_
    · refine Finset.sum_nbij
        (fun ν : Fin d → DiffSign => (ν k, Function.update ν k DiffSign.zero)) ?_ ?_ ?_ ?_
      · intro ν hν
        have hνk : ∀ j ∈ S, ν j = DiffSign.zero := by simpa using hν
        have h1 : ∀ j ∈ S ∪ {k}, (Function.update ν k DiffSign.zero) j = DiffSign.zero := by
          intro j hj
          rcases Finset.mem_union.mp hj with hjS | hjk
          · have hjk' : j ≠ k := fun hh => hkS (hh ▸ hjS)
            simpa [hjk'] using hνk j hjS
          · have hjeq : j = k := by simpa using hjk
            subst hjeq
            simp
        exact Finset.mem_product.mpr
          ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
      · intro ν _ ν' _ hh
        have h1 : ν k = ν' k := congrArg Prod.fst hh
        have h2 : Function.update ν k DiffSign.zero
            = Function.update ν' k DiffSign.zero := congrArg Prod.snd hh
        funext j
        by_cases hj : j = k
        · subst hj
          exact h1
        · have hj' := congrFun h2 j
          simpa [hj] using hj'
      · rintro ⟨z, μ⟩ hx
        have hx2 : ∀ j ∈ S ∪ {k}, μ j = DiffSign.zero := by simpa using hx
        refine ⟨Function.update μ k z, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          intro j hj
          have hjk : j ≠ k := fun hh => hkS (hh ▸ hj)
          have := hx2 j (Finset.mem_union.mpr (Or.inl hj))
          simpa [hjk] using this
        · refine Prod.ext ?_ ?_
          · simp
          · funext j
            by_cases hj : j = k
            · have hk : μ k = DiffSign.zero := hx2 k (by simp)
              rw [hj]
              simpa using hk.symm
            · simp [hj]
      · intro ν _
        congr 1
        funext j
        by_cases hj : j = k
        · subst hj
          simp
        · simp [hj]
    · simp [Finset.sum_product]

  have habsWS : ∀ (S : Finset (Fin d)),
      (∑ ν ∈ (Finset.univ.filter (fun ν : Fin d → DiffSign => ∀ j ∈ S, ν j = DiffSign.zero)),
        ∏ j, (if j ∈ S then (1 : ℝ) else (|DiffSign.weight (ν j)|)))
        = (2 : ℝ) ^ d / (2 : ℝ) ^ S.card := by
    intro S
    induction S using Finset.induction with
    | empty =>
      have h1 : (Finset.univ.filter (fun ν : Fin d → DiffSign =>
          ∀ j ∈ (∅ : Finset (Fin d)), ν j = DiffSign.zero)) = Finset.univ := by
        ext ν
        simp
      have hkey : (∑ ν : Fin d → DiffSign,
          ∏ j, (if j ∈ (∅ : Finset (Fin d)) then (1 : ℝ) else (|DiffSign.weight (ν j)|)))
          = ∏ _k : Fin d, (2 : ℝ) := by
        have hred : (∑ ν : Fin d → DiffSign,
            ∏ j, (if j ∈ (∅ : Finset (Fin d)) then (1 : ℝ) else (|DiffSign.weight (ν j)|)))
            = ∑ ν : Fin d → DiffSign, ∏ j, (|DiffSign.weight (ν j)|) :=
          Finset.sum_congr rfl (fun ν _ => Finset.prod_congr rfl (fun j _ => by simp))
        rw [hred]
        exact Eq.trans (hpi (fun (_ : Fin d) z => |DiffSign.weight z|))
          (by simp [hweight_sum])
      rw [h1, hkey]
      simp
    | insert k S hkS ih =>
      have hun : S ∪ {k} = insert k S := by
        ext j
        simp [Finset.mem_insert, or_comm]
      have hcard : (insert k S).card = S.card + 1 := Finset.card_insert_of_notMem hkS
      have htermp : ∀ (μ : Fin d → DiffSign) (z : DiffSign),
          (∏ j, (if j ∈ S then (1 : ℝ) else (|DiffSign.weight (Function.update μ k z j)|)))
            = |DiffSign.weight z| *
              ∏ j, (if j ∈ insert k S then (1 : ℝ) else (|DiffSign.weight (μ j)|)) := by
        intro μ z
        have hA : (∏ j, (if j ∈ S then (1 : ℝ) else (|DiffSign.weight (Function.update μ k z j)|)))
            = ∏ j, (if j = k then |DiffSign.weight z| else
                (if j ∈ insert k S then (1 : ℝ) else (|DiffSign.weight (μ j)|))) := by
          refine Finset.prod_congr rfl (fun j _ => ?_)
          by_cases hj : j = k
          · rw [hj]
            have hupd : (Function.update μ k z) k = z := by simp
            rw [if_neg hkS, hupd, if_pos rfl]
          · rw [if_neg hj]
            by_cases hjS : j ∈ S
            · rw [if_pos hjS, if_pos (Finset.mem_insert_of_mem hjS)]
            · rw [if_neg hjS]
              have hni : j ∉ insert k S := by
                intro h
                rcases Finset.mem_insert.mp h with h1 | h1
                · exact hj h1
                · exact hjS h1
              rw [if_neg hni]
              simp [hj]
        have hB : (∏ j, (if j = k then |DiffSign.weight z| else
              (if j ∈ insert k S then (1 : ℝ) else (|DiffSign.weight (μ j)|))))
            = |DiffSign.weight z| * ∏ j, (if j = k then (1 : ℝ) else
              (if j ∈ insert k S then (1 : ℝ) else (|DiffSign.weight (μ j)|))) := by
          have hpt : ∀ j : Fin d,
              (if j = k then |DiffSign.weight z| else
                (if j ∈ insert k S then (1 : ℝ) else (|DiffSign.weight (μ j)|)))
              = (if j = k then |DiffSign.weight z| else 1) *
                (if j = k then (1 : ℝ) else
                  (if j ∈ insert k S then (1 : ℝ) else (|DiffSign.weight (μ j)|))) := by
            intro j
            by_cases hj : j = k <;> simp [hj]
          rw [Finset.prod_congr rfl (fun j _ => hpt j), Finset.prod_mul_distrib]
          have hone : (∏ j : Fin d, if j = k then |DiffSign.weight z| else 1)
              = |DiffSign.weight z| := by
            rw [Finset.prod_ite_eq' (Finset.univ : Finset (Fin d)) k
              (fun _ => |DiffSign.weight z|)]
            simp
          rw [hone]
        have hC : (∏ j, (if j = k then (1 : ℝ) else
              (if j ∈ insert k S then (1 : ℝ) else (|DiffSign.weight (μ j)|))))
            = ∏ j, (if j ∈ insert k S then (1 : ℝ) else (|DiffSign.weight (μ j)|)) := by
          refine Finset.prod_congr rfl (fun j _ => ?_)
          by_cases hj : j = k
          · rw [hj]
            rw [if_pos rfl, if_pos (Finset.mem_insert_self k S)]
          · rw [if_neg hj]
        rw [hA, hB, hC]

      have hsplit := hsplit_zS S k hkS
        (fun ν => ∏ j, (if j ∈ S then (1 : ℝ) else (|DiffSign.weight (ν j)|)))
      rw [hun] at hsplit
      have hsplit' : (∑ ν ∈ (Finset.univ.filter (fun ν : Fin d → DiffSign =>
            ∀ j ∈ S, ν j = DiffSign.zero)),
          ∏ j, (if j ∈ S then (1 : ℝ) else (|DiffSign.weight (ν j)|)))
          = ∑ z : DiffSign,
            ∑ μ ∈ (Finset.univ.filter (fun μ : Fin d → DiffSign =>
              ∀ j ∈ insert k S, μ j = DiffSign.zero)),
              ∏ j, (if j ∈ S then (1 : ℝ) else
                (|DiffSign.weight (Function.update μ k z j)|)) := hsplit
      rw [ih] at hsplit'
      have hR : (∑ z : DiffSign,
            ∑ μ ∈ (Finset.univ.filter (fun μ : Fin d → DiffSign =>
              ∀ j ∈ insert k S, μ j = DiffSign.zero)),
              ∏ j, (if j ∈ S then (1 : ℝ) else
                (|DiffSign.weight (Function.update μ k z j)|)))
          = ∑ z : DiffSign, |DiffSign.weight z| *
              (∑ μ ∈ (Finset.univ.filter (fun μ : Fin d → DiffSign =>
                ∀ j ∈ insert k S, μ j = DiffSign.zero)),
                ∏ j, (if j ∈ insert k S then (1 : ℝ) else (|DiffSign.weight (μ j)|))) := by
        refine Finset.sum_congr rfl (fun z _ => ?_)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun μ _ => htermp μ z)
      have hZ : (∑ z : DiffSign, |DiffSign.weight z| *
              (∑ μ ∈ (Finset.univ.filter (fun μ : Fin d → DiffSign =>
                ∀ j ∈ insert k S, μ j = DiffSign.zero)),
                ∏ j, (if j ∈ insert k S then (1 : ℝ) else (|DiffSign.weight (μ j)|))))
          = 2 * (∑ μ ∈ (Finset.univ.filter (fun μ : Fin d → DiffSign =>
                ∀ j ∈ insert k S, μ j = DiffSign.zero)),
                ∏ j, (if j ∈ insert k S then (1 : ℝ) else (|DiffSign.weight (μ j)|))) := by
        rw [← Finset.sum_mul, hweight_sum]
      have hg2 : (2 : ℝ) ^ d / (2 : ℝ) ^ S.card
          = 2 * (∑ μ ∈ (Finset.univ.filter (fun μ : Fin d → DiffSign =>
                ∀ j ∈ insert k S, μ j = DiffSign.zero)),
                ∏ j, (if j ∈ insert k S then (1 : ℝ) else (|DiffSign.weight (μ j)|))) := by
        rw [hsplit', hR, hZ]
      have h2n : (2 : ℝ) ^ (S.card + 1) = (2 : ℝ) ^ S.card * 2 := by
        rw [pow_succ]

      have hfin : (∑ μ ∈ (Finset.univ.filter (fun μ : Fin d → DiffSign =>
                ∀ j ∈ insert k S, μ j = DiffSign.zero)),
                ∏ j, (if j ∈ insert k S then (1 : ℝ) else (|DiffSign.weight (μ j)|)))
          = (2 : ℝ) ^ d / (2 : ℝ) ^ (S.card + 1) := by
        rw [h2n]
        have h1 : (∑ μ ∈ (Finset.univ.filter (fun μ : Fin d → DiffSign =>
                ∀ j ∈ insert k S, μ j = DiffSign.zero)),
                ∏ j, (if j ∈ insert k S then (1 : ℝ) else (|DiffSign.weight (μ j)|)))
            = (2 : ℝ) ^ d / (2 : ℝ) ^ S.card / 2 := by
          rw [hg2]
          ring
        rw [h1, div_div]
      rw [hcard]
      exact hfin
  have hvertex_triv :
      ∀ (V : (Fin d → DiffSign) → (Fin d → ℝ)) (g : (Fin d → ℝ) → ℝ) (M : ℝ),
      0 ≤ M → (∀ ν : Fin d → DiffSign, |g (V ν)| ≤ M) →
      |∑ ν : Fin d → DiffSign, (∏ k, DiffSign.weight (ν k)) * g (V ν)|
        ≤ (2 : ℝ) ^ d * M := by
    intro V g M hM hb
    have hterm : ∀ ν : Fin d → DiffSign,
        |(∏ k, DiffSign.weight (ν k)) * g (V ν)| ≤ (∏ k, |DiffSign.weight (ν k)|) * M := by
      intro ν
      have hnn : (0 : ℝ) ≤ ∏ k, |DiffSign.weight (ν k)| :=
        Finset.prod_nonneg (fun k _ => abs_nonneg _)
      have hstep : (∏ k, |DiffSign.weight (ν k)|) * |g (V ν)| ≤
          (∏ k, |DiffSign.weight (ν k)|) * M :=
        mul_le_mul_of_nonneg_left (hb ν) hnn
      rw [abs_mul, Finset.abs_prod]
      exact hstep
    have hsum : (∑ ν : Fin d → DiffSign, |(∏ k, DiffSign.weight (ν k)) * g (V ν)|)
        ≤ (2 : ℝ) ^ d * M := by
      have h2 : (∑ ν : Fin d → DiffSign, ∏ k, |DiffSign.weight (ν k)|) = (2 : ℝ) ^ d := by
        rw [hpi (fun (_ : Fin d) (z : DiffSign) => |DiffSign.weight z|)]
        simp [hweight_sum]
      calc (∑ ν : Fin d → DiffSign, |(∏ k, DiffSign.weight (ν k)) * g (V ν)|)
          ≤ ∑ ν : Fin d → DiffSign, (∏ k, |DiffSign.weight (ν k)|) * M :=
            Finset.sum_le_sum (fun ν _ => hterm ν)
        _ = (∑ ν : Fin d → DiffSign, ∏ k, |DiffSign.weight (ν k)|) * M := by
            rw [← Finset.sum_mul]
        _ = (2 : ℝ) ^ d * M := by rw [h2]
    have hub : (∑ ν : Fin d → DiffSign, (∏ k, DiffSign.weight (ν k)) * g (V ν))
        ≤ ∑ ν : Fin d → DiffSign, |(∏ k, DiffSign.weight (ν k)) * g (V ν)| :=
      Finset.sum_le_sum (fun ν _ => le_abs_self _)
    have hlb : -(∑ ν : Fin d → DiffSign, (∏ k, DiffSign.weight (ν k)) * g (V ν))
        ≤ ∑ ν : Fin d → DiffSign, |(∏ k, DiffSign.weight (ν k)) * g (V ν)| := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum (fun ν _ => neg_le_abs _)
    rw [abs_le]
    constructor <;> linarith
  have hconst_two : ∀ (k : Fin d) (kap : ℝ), 0 ≤ kap → kap ≤ 2 →
      (h k) ^ 2 / 8 ≤ 2 * (h k) ^ kap := by
    intro k kap hk0 hk2
    have h2 : (h k) ^ (2 : ℝ) = (h k) ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hle : (h k) ^ (2 : ℝ) ≤ (h k) ^ kap := hpow_antitone k kap 2 hk2
    have hpos : (0 : ℝ) ≤ (h k) ^ kap := le_of_lt (hpow_pos k kap)
    have hnn2 : (0 : ℝ) ≤ (h k) ^ (2 : ℝ) := le_of_lt (hpow_pos k 2)
    rw [← h2]
    linarith



  have hdirList_zero : dirList (fun _ : Fin d => 0) = [] := by
    have hflat_nil : ∀ l : List (Fin d),
        List.flatten (l.map (fun k : Fin d => List.replicate (0 : ℕ) k)) = [] := by
      intro l
      induction l with
      | nil => rfl
      | cons a t ih => simp [ih]
    rw [dirList]
    exact hflat_nil _
  have hpart_zero : partialDeriv (fun _ : Fin d => 0) f = f := by
    rw [partialDeriv, hdirList_zero]
    rfl
  have hlevel_one : ∀ (k : Fin d) (q t : ℝ), 0 < q → q < 2 → q < s →
      ∀ (y : Fin d → ℝ), y ∈ unitCube d →
      (fun j => if j = k then y j - t else y j) ∈ unitCube d →
      (fun j => if j = k then y j + t else y j) ∈ unitCube d →
      |t| ≤ 1 →
      |f y - (1 / 2) * f (fun j => if j = k then y j - t else y j)
        - (1 / 2) * f (fun j => if j = k then y j + t else y j)| ≤ |t| ^ q := by
    intro k q t hq hq2 hqs y hy hy1 hy2 ht
    have h := statopia_math_node_1292355002_04a03b6e d hd s hs f ⟨hP1, hP2, hP3⟩
      (fun _ => 0) q hq hq2 (by simpa using hqs) k t ht y hy hy1 hy2
    rw [hpart_zero] at h
    exact h
  have hlevel_two : ∀ (k : Fin d) (t : ℝ),
      ∀ (y : Fin d → ℝ), y ∈ unitCube d →
      (fun j => if j = k then y j - t else y j) ∈ unitCube d →
      (fun j => if j = k then y j + t else y j) ∈ unitCube d →
      |t| ≤ 1 →
      |f y - (1 / 2) * f (fun j => if j = k then y j - t else y j)
        - (1 / 2) * f (fun j => if j = k then y j + t else y j)| ≤ |t| ^ 2 := by
    intro k t y hy hy1 hy2 ht
    have hw : ((∑ j : Fin d, (0 : ℕ) : ℕ) : ℝ) + 2 ≤ ((holderOrder s : ℕ) : ℝ) := by
      have h2 : (2 : ℝ) ≤ ((holderOrder s : ℕ) : ℝ) := by exact_mod_cast hn_two
      simpa using h2
    have h := statopia_math_node_3655743918_86fb9717 d hd s hs f ⟨hP1, hP2, hP3⟩
      (fun _ => 0) hw k t ht y hy hy1 hy2
    rw [hpart_zero] at h
    exact h
  have hslice_bound : ∀ (k : Fin d) (q : ℝ), 0 < q → q ≤ 2 → q < s →
      ∀ (y : Fin d → ℝ), y ∈ unitCube d →
      (fun j => if j = k then y j - h k / 2 else y j) ∈ unitCube d →
      (fun j => if j = k then y j + h k / 2 else y j) ∈ unitCube d →
      |f y - (1 / 2) * f (fun j => if j = k then y j - h k / 2 else y j)
        - (1 / 2) * f (fun j => if j = k then y j + h k / 2 else y j)| ≤ (h k / 2) ^ q := by
    intro k q hq0 hq2 hqs y hy hy1 hy2
    have ht : |h k / 2| ≤ 1 := by
      rw [abs_of_pos (hhalf_pos k)]
      linarith [hh_le_one k]
    rcases lt_or_eq_of_le hq2 with hqlt | hqeq
    · have h := hlevel_one k q (h k / 2) hq0 hqlt hqs y hy hy1 hy2 ht
      rwa [abs_of_pos (hhalf_pos k)] at h
    · have hcase := hlevel_two k (h k / 2) y hy hy1 hy2 ht
      have hb : (h k / 2) ^ (2 : ℝ) = (h k / 2) ^ 2 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hqeq, hb]
      rwa [abs_of_pos (hhalf_pos k)] at hcase
  have hslice_two_gen : ∀ (w : Fin d → ℕ) (k : Fin d),
      ((∑ j, w j : ℕ) : ℝ) + 2 ≤ ((holderOrder s : ℕ) : ℝ) →
      ∀ (y : Fin d → ℝ), y ∈ unitCube d →
      (fun j => if j = k then y j - h k / 2 else y j) ∈ unitCube d →
      (fun j => if j = k then y j + h k / 2 else y j) ∈ unitCube d →
      |partialDeriv w f y
        - (1 / 2) * partialDeriv w f (fun j => if j = k then y j - h k / 2 else y j)
        - (1 / 2) * partialDeriv w f (fun j => if j = k then y j + h k / 2 else y j)|
        ≤ (h k / 2) ^ 2 := by
    intro w k hw y hy hy1 hy2
    have ht : |h k / 2| ≤ 1 := by
      rw [abs_of_pos (hhalf_pos k)]
      linarith [hh_le_one k]
    have h := statopia_math_node_3655743918_86fb9717 d hd s hs f ⟨hP1, hP2, hP3⟩
      w hw k (h k / 2) ht y hy hy1 hy2
    rwa [abs_of_pos (hhalf_pos k)] at h
  have hslice_two_form : ∀ (w : Fin d → ℕ) (k : Fin d),
      ((∑ j, w j : ℕ) : ℝ) + 2 ≤ ((holderOrder s : ℕ) : ℝ) →
      ∀ (kap : ℝ), 0 ≤ kap → kap ≤ 2 →
      ∀ (y : Fin d → ℝ), y ∈ unitCube d →
      (fun j => if j = k then y j - h k / 2 else y j) ∈ unitCube d →
      (fun j => if j = k then y j + h k / 2 else y j) ∈ unitCube d →
      |partialDeriv w f y
        - (1 / 2) * partialDeriv w f (fun j => if j = k then y j - h k / 2 else y j)
        - (1 / 2) * partialDeriv w f (fun j => if j = k then y j + h k / 2 else y j)|
        ≤ 2 * (h k) ^ kap := by
    intro w k hw kap hk0 hk2 y hy hy1 hy2
    have h1 := hslice_two_gen w k hw y hy hy1 hy2
    have hnn : (0 : ℝ) ≤ (h k) ^ kap := le_of_lt (hpow_pos k kap)
    have hstep : (h k) ^ (2 : ℝ) ≤ 2 * (h k) ^ kap := by
      have hle := hpow_antitone k kap 2 hk2
      linarith
    have hhalf : (h k / 2) ^ 2 ≤ (h k) ^ (2 : ℝ) := by
      have h2 : (h k) ^ (2 : ℝ) = (h k) ^ 2 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [h2]
      nlinarith [hh_pos k]
    exact le_trans h1 (le_trans hhalf hstep)




  have hpath_deriv : ∀ (g : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) (k : Fin d) (t : ℝ),
      DifferentiableWithinAt ℝ g (unitCube d) (fun j => if j = k then y j + t else y j) →
      (∀ᶠ s in nhds t, (fun j => if j = k then y j + s else y j) ∈ unitCube d) →
      HasDerivAt (fun s => g (fun j => if j = k then y j + s else y j))
        (coordDerivWithin k g (fun j => if j = k then y j + t else y j)) t := by
    intro g y k t hdiff hev
    have hline : HasDerivAt (fun s : ℝ => fun j : Fin d => if j = k then y j + s else y j)
        (Pi.single k (1 : ℝ) : Fin d → ℝ) t := by
      have hfun : (fun s : ℝ => fun j : Fin d => if j = k then y j + s else y j)
          = fun s : ℝ => y + s • (Pi.single k (1 : ℝ) : Fin d → ℝ) := by
        funext s j
        by_cases hj : j = k <;> simp [hj]
      rw [hfun]
      refine (hasDerivAt_const_add_iff (y : Fin d → ℝ)).2 ?_
      simpa using HasDerivAt.smul_const (hasDerivAt_id t) (Pi.single k (1 : ℝ) : Fin d → ℝ)
    have hcomp := hdiff.hasFDerivWithinAt.comp_hasDerivAt t hline hev
    simpa only [coordDerivWithin, Function.comp] using hcomp
  have hfib_two : ∀ (k ℓ : Fin d), ℓ ≠ k →
      (∑ μ ∈ (Finset.univ.filter (fun μ : Fin d → DiffSign =>
          ∀ j ∈ ({k, ℓ} : Finset (Fin d)), μ j = DiffSign.zero)),
        ∏ j, (if j ∈ ({k, ℓ} : Finset (Fin d)) then (1 : ℝ) else |DiffSign.weight (μ j)|))
        = (2 : ℝ) ^ d / 4 := by
    intro k ℓ hℓk
    rw [habsWS ({k, ℓ} : Finset (Fin d))]
    have hc : ({k, ℓ} : Finset (Fin d)).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simpa [Finset.mem_singleton] using hℓk.symm),
        Finset.card_singleton]
    rw [hc]
    norm_num







  have hfib_charge_two : ∀ (k ℓ : Fin d), ℓ ≠ k →
      ∀ (Y : (Fin d → DiffSign) → ℝ) (M : ℝ), 0 ≤ M →
      (∀ μ : Fin d → DiffSign, μ k = DiffSign.zero → μ ℓ = DiffSign.zero → |Y μ| ≤ M) →
      |∑ μ ∈ (Finset.univ.filter (fun μ : Fin d → DiffSign =>
          ∀ j ∈ ({k, ℓ} : Finset (Fin d)), μ j = DiffSign.zero)),
        (∏ j, (if j ∈ ({k, ℓ} : Finset (Fin d)) then (1 : ℝ) else DiffSign.weight (μ j))) * Y μ|
        ≤ ((2 : ℝ) ^ d / 4) * M := by
    intro k ℓ hℓk Y M hM hb
    set S : Finset (Fin d) := {k, ℓ} with hS
    set F : Finset (Fin d → DiffSign) :=
      Finset.univ.filter (fun μ : Fin d → DiffSign => ∀ j ∈ S, μ j = DiffSign.zero) with hF
    have hW : (∑ μ ∈ F, ∏ j, (if j ∈ S then (1 : ℝ) else |DiffSign.weight (μ j)|))
        = (2 : ℝ) ^ d / 4 := by
      rw [hF, hS]
      exact hfib_two k ℓ hℓk
    have hterm : ∀ μ ∈ F,
        |(∏ j, (if j ∈ S then (1 : ℝ) else DiffSign.weight (μ j))) * Y μ|
          ≤ (∏ j, (if j ∈ S then (1 : ℝ) else |DiffSign.weight (μ j)|)) * M := by
      intro μ hμ
      have hμS : ∀ j ∈ S, μ j = DiffSign.zero := by
        rw [hF] at hμ
        simpa using hμ
      have hk : μ k = DiffSign.zero := hμS k (by rw [hS]; simp)
      have hl : μ ℓ = DiffSign.zero := hμS ℓ (by rw [hS]; simp)
      have hnn : (0 : ℝ) ≤ ∏ j, (if j ∈ S then (1 : ℝ) else |DiffSign.weight (μ j)|) :=
        Finset.prod_nonneg (fun j _ => by by_cases hj : j ∈ S <;> simp [hj])
      have habs : |∏ j, (if j ∈ S then (1 : ℝ) else DiffSign.weight (μ j))|
          = ∏ j, (if j ∈ S then (1 : ℝ) else |DiffSign.weight (μ j)|) := by
        rw [Finset.abs_prod]
        exact Finset.prod_congr rfl (fun j _ => by by_cases hj : j ∈ S <;> simp [hj])
      rw [abs_mul, habs]
      exact mul_le_mul_of_nonneg_left (hb μ hk hl) hnn
    have hsum : (∑ μ ∈ F,
          |(∏ j, (if j ∈ S then (1 : ℝ) else DiffSign.weight (μ j))) * Y μ|)
        ≤ ((2 : ℝ) ^ d / 4) * M := by
      calc (∑ μ ∈ F, |(∏ j, (if j ∈ S then (1 : ℝ) else DiffSign.weight (μ j))) * Y μ|)
          ≤ ∑ μ ∈ F, (∏ j, (if j ∈ S then (1 : ℝ) else |DiffSign.weight (μ j)|)) * M :=
            Finset.sum_le_sum hterm
        _ = (∑ μ ∈ F, ∏ j, (if j ∈ S then (1 : ℝ) else |DiffSign.weight (μ j)|)) * M := by
            rw [Finset.sum_mul]
        _ = ((2 : ℝ) ^ d / 4) * M := by rw [hW]
    have hub : (∑ μ ∈ F, (∏ j, (if j ∈ S then (1 : ℝ) else DiffSign.weight (μ j))) * Y μ)
        ≤ ∑ μ ∈ F, |(∏ j, (if j ∈ S then (1 : ℝ) else DiffSign.weight (μ j))) * Y μ| :=
      Finset.sum_le_sum (fun μ _ => le_abs_self _)
    have hlb : -(∑ μ ∈ F, (∏ j, (if j ∈ S then (1 : ℝ) else DiffSign.weight (μ j))) * Y μ)
        ≤ ∑ μ ∈ F, |(∏ j, (if j ∈ S then (1 : ℝ) else DiffSign.weight (μ j))) * Y μ| := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum (fun μ _ => neg_le_abs _)
    refine abs_le.mpr ⟨?_, le_trans hub hsum⟩
    linarith

  have hslice_frac_gen : ∀ (w : Fin d → ℕ) (q : ℝ), 0 < q → q < 2 →
      ((∑ j, w j : ℕ) : ℝ) + q < s →
      ∀ (k : Fin d) (t : ℝ), |t| ≤ 1 → ∀ (y : Fin d → ℝ), y ∈ unitCube d →
      (fun j => if j = k then y j - t else y j) ∈ unitCube d →
      (fun j => if j = k then y j + t else y j) ∈ unitCube d →
      |partialDeriv w f y
        - (1 / 2) * partialDeriv w f (fun j => if j = k then y j - t else y j)
        - (1 / 2) * partialDeriv w f (fun j => if j = k then y j + t else y j)|
        ≤ |t| ^ q := by
    intro w q hq hq2 hqs k t ht y hy hy1 hy2
    exact statopia_math_node_1292355002_04a03b6e d hd s hs f ⟨hP1, hP2, hP3⟩
      w q hq hq2 hqs k t ht y hy hy1 hy2

  set V : (Fin d → DiffSign) → (Fin d → ℝ) := fun ν k => x0 k +
    (match ν k with
      | DiffSign.neg => (-1 : ℝ)
      | DiffSign.zero => (0 : ℝ)
      | DiffSign.pos => (1 : ℝ)) * (h k / 2) with hV
  have hVmem : ∀ ν : Fin d → DiffSign, V ν ∈ unitCube d := by
    intro ν
    rw [hV]
    exact hvertex_mem ν
  have hVbound : ∀ ν : Fin d → DiffSign, |f (V ν)| ≤ 1 := by
    intro ν
    have h1 := hpoint (fun _ : Fin d => 0) (V ν) (hVmem ν) (by simp)
    rwa [hpart_zero] at h1
  have hVupdate : ∀ (ν : Fin d → DiffSign) (k : Fin d) (z : DiffSign),
      V (Function.update ν k z)
        = fun j => if j = k then x0 j + (match z with
            | DiffSign.neg => (-1 : ℝ)
            | DiffSign.zero => (0 : ℝ)
            | DiffSign.pos => (1 : ℝ)) * (h j / 2)
          else x0 j + (match ν j with
            | DiffSign.neg => (-1 : ℝ)
            | DiffSign.zero => (0 : ℝ)
            | DiffSign.pos => (1 : ℝ)) * (h j / 2) := by
    intro ν k z
    rw [hV]
    exact hvertex_shift_gen x0 ν k z
  have hVform : ∀ (k : Fin d) (μ : Fin d → DiffSign), μ k = DiffSign.zero → ∀ (t : ℝ),
      (fun j => if j = k then x0 j + t
        else x0 j + (match μ j with
          | DiffSign.neg => (-1 : ℝ)
          | DiffSign.zero => (0 : ℝ)
          | DiffSign.pos => (1 : ℝ)) * (h j / 2))
        = fun j => if j = k then V μ j + t else V μ j := by
    intro k μ hμ t
    rw [hV]
    funext j
    by_cases hj : j = k
    · subst hj
      rw [if_pos rfl, if_pos rfl]
      simp [hμ]
    · rw [if_neg hj, if_neg hj]

  have hvertex0 : |∑ ν : Fin d → DiffSign,
      (∏ k, DiffSign.weight (ν k)) * f (V ν)| ≤ (2 : ℝ) ^ d := by
    have h2 := hvertex_triv V f 1 zero_le_one hVbound
    simpa using h2
  have hfib_sup : ∀ (S : Finset (Fin d)) (V : (Fin d → DiffSign) → (Fin d → ℝ))
      (g : (Fin d → ℝ) → ℝ) (M : ℝ), 0 ≤ M → (∀ ν : Fin d → DiffSign, |g (V ν)| ≤ M) →
      |∑ ν ∈ (Finset.univ.filter (fun ν : Fin d → DiffSign => ∀ j ∈ S, ν j = DiffSign.zero)),
          (∏ j, (if j ∈ S then (1 : ℝ) else DiffSign.weight (ν j))) * g (V ν)|
        ≤ ((2 : ℝ) ^ d / (2 : ℝ) ^ S.card) * M := by
    intro S V g M hM hb
    set F : Finset (Fin d → DiffSign) :=
      Finset.univ.filter (fun ν : Fin d → DiffSign => ∀ j ∈ S, ν j = DiffSign.zero) with hF
    have hW : (∑ ν ∈ F, ∏ j, (if j ∈ S then (1 : ℝ) else |DiffSign.weight (ν j)|))
        = (2 : ℝ) ^ d / (2 : ℝ) ^ S.card := by
      rw [hF]
      exact habsWS S
    have hterm : ∀ ν ∈ F,
        |(∏ j, (if j ∈ S then (1 : ℝ) else DiffSign.weight (ν j))) * g (V ν)|
          ≤ (∏ j, (if j ∈ S then (1 : ℝ) else |DiffSign.weight (ν j)|)) * M := by
      intro ν _
      have hnn : (0 : ℝ) ≤ ∏ j, (if j ∈ S then (1 : ℝ) else |DiffSign.weight (ν j)|) :=
        Finset.prod_nonneg (fun j _ => by by_cases hj : j ∈ S <;> simp [hj])
      have habs : |∏ j, (if j ∈ S then (1 : ℝ) else DiffSign.weight (ν j))|
          = ∏ j, (if j ∈ S then (1 : ℝ) else |DiffSign.weight (ν j)|) := by
        rw [Finset.abs_prod]
        exact Finset.prod_congr rfl (fun j _ => by by_cases hj : j ∈ S <;> simp [hj])
      rw [abs_mul, habs]
      exact mul_le_mul_of_nonneg_left (hb ν) hnn
    have hsum : (∑ ν ∈ F,
          |(∏ j, (if j ∈ S then (1 : ℝ) else DiffSign.weight (ν j))) * g (V ν)|)
        ≤ ((2 : ℝ) ^ d / (2 : ℝ) ^ S.card) * M := by
      calc (∑ ν ∈ F, |(∏ j, (if j ∈ S then (1 : ℝ) else DiffSign.weight (ν j))) * g (V ν)|)
          ≤ ∑ ν ∈ F, (∏ j, (if j ∈ S then (1 : ℝ) else |DiffSign.weight (ν j)|)) * M :=
            Finset.sum_le_sum hterm
        _ = (∑ ν ∈ F, ∏ j, (if j ∈ S then (1 : ℝ) else |DiffSign.weight (ν j)|)) * M := by
            rw [Finset.sum_mul]
        _ = ((2 : ℝ) ^ d / (2 : ℝ) ^ S.card) * M := by rw [hW]
    have hub : (∑ ν ∈ F, (∏ j, (if j ∈ S then (1 : ℝ) else DiffSign.weight (ν j))) * g (V ν))
        ≤ ∑ ν ∈ F, |(∏ j, (if j ∈ S then (1 : ℝ) else DiffSign.weight (ν j))) * g (V ν)| :=
      Finset.sum_le_sum (fun ν _ => le_abs_self _)
    have hlb : -(∑ ν ∈ F, (∏ j, (if j ∈ S then (1 : ℝ) else DiffSign.weight (ν j))) * g (V ν))
        ≤ ∑ ν ∈ F, |(∏ j, (if j ∈ S then (1 : ℝ) else DiffSign.weight (ν j))) * g (V ν)| := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum (fun ν _ => neg_le_abs _)
    refine abs_le.mpr ⟨?_, le_trans hub hsum⟩
    linarith

  have hinsert : ∀ (k : Fin d),
      (∑ ν : Fin d → DiffSign, (∏ j, DiffSign.weight (ν j)) *
        f (fun j => x0 j + (match ν j with
          | DiffSign.neg => (-1 : ℝ)
          | DiffSign.zero => (0 : ℝ)
          | DiffSign.pos => (1 : ℝ)) * (h j / 2)))
        = ∑ μ ∈ (Finset.univ.filter (fun μ : Fin d → DiffSign => μ k = DiffSign.zero)),
            (∏ j, (if j = k then (1 : ℝ) else DiffSign.weight (μ j))) *
              (f (fun j => if j = k then x0 j + (0 : ℝ) else x0 j + (match μ j with
                  | DiffSign.neg => (-1 : ℝ)
                  | DiffSign.zero => (0 : ℝ)
                  | DiffSign.pos => (1 : ℝ)) * (h j / 2))
                - (1 / 2) * f (fun j => if j = k then x0 j + (-(h k / 2)) else x0 j + (match μ j with
                  | DiffSign.neg => (-1 : ℝ)
                  | DiffSign.zero => (0 : ℝ)
                  | DiffSign.pos => (1 : ℝ)) * (h j / 2))
                - (1 / 2) * f (fun j => if j = k then x0 j + (h k / 2) else x0 j + (match μ j with
                  | DiffSign.neg => (-1 : ℝ)
                  | DiffSign.zero => (0 : ℝ)
                  | DiffSign.pos => (1 : ℝ)) * (h j / 2))) := by
    intro k
    set Phi : ℝ → ℝ := fun t =>
      ∑ μ ∈ (Finset.univ.filter (fun μ : Fin d → DiffSign => μ k = DiffSign.zero)),
        (∏ j, (if j = k then (1 : ℝ) else DiffSign.weight (μ j))) *
          f (fun j => if j = k then x0 j + t
            else x0 j + (match μ j with
              | DiffSign.neg => (-1 : ℝ)
              | DiffSign.zero => (0 : ℝ)
              | DiffSign.pos => (1 : ℝ)) * (h j / 2)) with hPhi
    have hfac := hfactor_gen f x0 k Phi (fun t => by simp only [hPhi])
    rw [hfac]
    simp only [hPhi, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun μ _ => by ring)
  have hpt3 : ∀ (k : Fin d) (q : ℝ), 0 < q → q ≤ 2 → q < s →
      ∀ μ : Fin d → DiffSign, μ k = DiffSign.zero →
      |f (fun j => if j = k then x0 j + (0 : ℝ) else x0 j + (match μ j with
          | DiffSign.neg => (-1 : ℝ)
          | DiffSign.zero => (0 : ℝ)
          | DiffSign.pos => (1 : ℝ)) * (h j / 2))
        - (1 / 2) * f (fun j => if j = k then x0 j + (-(h k / 2)) else x0 j + (match μ j with
          | DiffSign.neg => (-1 : ℝ)
          | DiffSign.zero => (0 : ℝ)
          | DiffSign.pos => (1 : ℝ)) * (h j / 2))
        - (1 / 2) * f (fun j => if j = k then x0 j + (h k / 2) else x0 j + (match μ j with
          | DiffSign.neg => (-1 : ℝ)
          | DiffSign.zero => (0 : ℝ)
          | DiffSign.pos => (1 : ℝ)) * (h j / 2))|
        ≤ (h k / 2) ^ q := by
    intro k q hq0 hq2 hqs μ hμk
    have e0 : (fun j => if j = k then V μ j + 0 else V μ j) = V μ := by
      funext j
      by_cases hj : j = k <;> simp [hj]
    have e1 : (fun j => if j = k then V μ j + (-(h k / 2)) else V μ j)
        = fun j => if j = k then V μ j - h k / 2 else V μ j := by
      funext j
      by_cases hj : j = k <;> simp [hj, sub_eq_add_neg]
    have hk1 : h k / 2 ≤ V μ k := by
      simp [hV, hμk]
      linarith [hx0_lower k]
    have hk2 : V μ k ≤ 1 - h k / 2 := by
      simp [hV, hμk]
      linarith [hx0_upper k]
    have hmem1 : (fun j => if j = k then V μ j - h k / 2 else V μ j) ∈ unitCube d := by
      have h := (hseg_keep (V μ) (∅ : Finset (Fin d)) (hVmem μ) (by simp) k (by simp)
        hk1 hk2 (-(h k / 2)) (by rw [abs_neg, abs_of_pos (hhalf_pos k)])).1
      simpa using h
    have hmem2 : (fun j => if j = k then V μ j + h k / 2 else V μ j) ∈ unitCube d := by
      exact (hseg_keep (V μ) (∅ : Finset (Fin d)) (hVmem μ) (by simp) k (by simp)
        hk1 hk2 (h k / 2) (by rw [abs_of_pos (hhalf_pos k)])).1
    rw [hVform k μ hμk 0, e0, hVform k μ hμk (-(h k / 2)), e1, hVform k μ hμk (h k / 2)]
    exact hslice_bound k q hq0 hq2 hqs (V μ) (hVmem μ) hmem1 hmem2
  have habsw : ∀ (k : Fin d) (μ : Fin d → DiffSign),
      |∏ j, (if j = k then (1 : ℝ) else DiffSign.weight (μ j))|
        = ∏ j, (if j = k then (1 : ℝ) else |DiffSign.weight (μ j)|) := by
    intro k μ
    rw [Finset.abs_prod]
    exact Finset.prod_congr rfl (fun j _ => by by_cases hj : j = k <;> simp [hj])
  have hbeta_lt_s : ∀ k : Fin d, beta k < s := by
    intro k
    have h1 : beta k ≤ ∑ j, beta j :=
      Finset.single_le_sum (fun j _ => hbeta_nonneg j) (Finset.mem_univ k)
    linarith [hbeta_sum_lt]
  have hWinvS : ∀ (S : Finset (Fin d)) (ℓ : Fin d), ℓ ∈ S →
      ∀ (μ : Fin d → DiffSign) (z : DiffSign),
      (∏ j, (if j ∈ S then (1 : ℝ) else DiffSign.weight (Function.update μ ℓ z j)))
        = ∏ j, (if j ∈ S then (1 : ℝ) else DiffSign.weight (μ j)) := by
    intro S ℓ hℓS μ z
    refine Finset.prod_congr rfl ?_
    intro j _
    by_cases hj : j ∈ S
    · rw [if_pos hj, if_pos hj]
    · have hjl : j ≠ ℓ := fun hh => hj (hh ▸ hℓS)
      simp [hj, hjl]

  have hmono : ∀ (X : ℝ) (al : Fin d → ℝ), (∀ k, beta k ≤ al k) → (∀ k, 0 ≤ al k) →
      |X| ≤ (2 : ℝ) ^ d * ∏ k, (h k) ^ (al k) →
      |X| ≤ (2 : ℝ) ^ d * ∏ k, (h k) ^ (beta k) := by
    intro X al hle _ hb
    refine le_trans hb (mul_le_mul_of_nonneg_left ?_ (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ d))
    exact Finset.prod_le_prod (fun k _ => le_of_lt (hpow_pos k (al k)))
      (fun k _ => hpow_antitone k (beta k) (al k) (hle k))
  have hvertex0_form : |∑ ν : Fin d → DiffSign,
      (∏ k, DiffSign.weight (ν k)) * f (V ν)|
      ≤ (2 : ℝ) ^ d * ∏ k, (h k) ^ ((fun _ : Fin d => (0 : ℝ)) k) := by
    have h1 : (∏ k : Fin d, (h k) ^ ((fun _ : Fin d => (0 : ℝ)) k)) = 1 := by
      simp
    rw [h1, mul_one]
    exact hvertex0
  have hwk : ∀ (k : Fin d),
      (∑ μ ∈ (Finset.univ.filter (fun μ : Fin d → DiffSign => μ k = DiffSign.zero)),
        ∏ j, (if j = k then (1 : ℝ) else |DiffSign.weight (μ j)|)) ≤ (2 : ℝ) ^ d := by
    intro k
    have hsame : (∑ ν ∈ (Finset.univ.filter (fun ν : Fin d → DiffSign =>
          ∀ j ∈ ({k} : Finset (Fin d)), ν j = DiffSign.zero)),
        ∏ j, (if j ∈ ({k} : Finset (Fin d)) then (1 : ℝ) else |DiffSign.weight (ν j)|))
        = (∑ μ ∈ (Finset.univ.filter (fun μ : Fin d → DiffSign => μ k = DiffSign.zero)),
            ∏ j, (if j = k then (1 : ℝ) else |DiffSign.weight (μ j)|)) := by
      simp [Finset.mem_singleton]
    rw [← hsame, habsWS ({k} : Finset (Fin d))]
    have hc : ({k} : Finset (Fin d)).card = 1 := by simp
    rw [hc, pow_one]
    have hdiv : (2 : ℝ) ^ d / 2 = (2 : ℝ) ^ d * (1 / 2) := by ring
    rw [hdiv]
    have hp : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    linarith
  have hfib_charge : ∀ (k : Fin d) (Y : (Fin d → DiffSign) → ℝ) (M : ℝ), 0 ≤ M →
      (∀ μ : Fin d → DiffSign, μ k = DiffSign.zero → |Y μ| ≤ M) →
      |∑ μ ∈ (Finset.univ.filter (fun μ : Fin d → DiffSign => μ k = DiffSign.zero)),
          (∏ j, (if j = k then (1 : ℝ) else DiffSign.weight (μ j))) * Y μ|
        ≤ (2 : ℝ) ^ d * M := by
    intro k Y M hM hb
    set F : Finset (Fin d → DiffSign) :=
      Finset.univ.filter (fun μ : Fin d → DiffSign => μ k = DiffSign.zero) with hF
    have hterm : ∀ μ ∈ F,
        |(∏ j, (if j = k then (1 : ℝ) else DiffSign.weight (μ j))) * Y μ|
          ≤ (∏ j, (if j = k then (1 : ℝ) else |DiffSign.weight (μ j)|)) * M := by
      intro μ hμ
      have hμk : μ k = DiffSign.zero := by
        rw [hF] at hμ
        simpa using hμ
      have hnn : (0 : ℝ) ≤ ∏ j, (if j = k then (1 : ℝ) else |DiffSign.weight (μ j)|) :=
        Finset.prod_nonneg (fun j _ => by by_cases hj : j = k <;> simp [hj])
      rw [abs_mul, habsw k μ]
      exact mul_le_mul_of_nonneg_left (hb μ hμk) hnn
    have hsum : (∑ μ ∈ F, |(∏ j, (if j = k then (1 : ℝ) else DiffSign.weight (μ j))) * Y μ|)
        ≤ (2 : ℝ) ^ d * M := by
      calc (∑ μ ∈ F, |(∏ j, (if j = k then (1 : ℝ) else DiffSign.weight (μ j))) * Y μ|)
          ≤ ∑ μ ∈ F, (∏ j, (if j = k then (1 : ℝ) else |DiffSign.weight (μ j)|)) * M :=
            Finset.sum_le_sum hterm
        _ = (∑ μ ∈ F, ∏ j, (if j = k then (1 : ℝ) else |DiffSign.weight (μ j)|)) * M := by
            rw [Finset.sum_mul]
        _ ≤ (2 : ℝ) ^ d * M := by
            refine mul_le_mul_of_nonneg_right ?_ hM
            rw [hF]
            exact hwk k
    have hub : (∑ μ ∈ F, (∏ j, (if j = k then (1 : ℝ) else DiffSign.weight (μ j))) * Y μ)
        ≤ ∑ μ ∈ F, |(∏ j, (if j = k then (1 : ℝ) else DiffSign.weight (μ j))) * Y μ| :=
      Finset.sum_le_sum (fun μ _ => le_abs_self _)
    have hlb : -(∑ μ ∈ F, (∏ j, (if j = k then (1 : ℝ) else DiffSign.weight (μ j))) * Y μ)
        ≤ ∑ μ ∈ F, |(∏ j, (if j = k then (1 : ℝ) else DiffSign.weight (μ j))) * Y μ| := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum (fun μ _ => neg_le_abs _)
    exact abs_le.mpr ⟨by linarith, le_trans hub hsum⟩
  have hvertex_one : ∀ (k : Fin d) (q : ℝ), 0 < q → q ≤ 2 → q < s →
      |∑ ν : Fin d → DiffSign, (∏ j, DiffSign.weight (ν j)) *
        f (fun j => x0 j + (match ν j with
          | DiffSign.neg => (-1 : ℝ)
          | DiffSign.zero => (0 : ℝ)
          | DiffSign.pos => (1 : ℝ)) * (h j / 2))|
        ≤ (2 : ℝ) ^ d * (h k) ^ q := by
    intro k q hq0 hq2 hqs
    rw [hinsert k]
    refine le_trans (hfib_charge k (fun μ => f (fun j => if j = k then x0 j + (0 : ℝ)
        else x0 j + (match μ j with
          | DiffSign.neg => (-1 : ℝ)
          | DiffSign.zero => (0 : ℝ)
          | DiffSign.pos => (1 : ℝ)) * (h j / 2))
      - (1 / 2) * f (fun j => if j = k then x0 j + (-(h k / 2)) else x0 j + (match μ j with
          | DiffSign.neg => (-1 : ℝ)
          | DiffSign.zero => (0 : ℝ)
          | DiffSign.pos => (1 : ℝ)) * (h j / 2))
      - (1 / 2) * f (fun j => if j = k then x0 j + (h k / 2) else x0 j + (match μ j with
          | DiffSign.neg => (-1 : ℝ)
          | DiffSign.zero => (0 : ℝ)
          | DiffSign.pos => (1 : ℝ)) * (h j / 2)))
      ((h k / 2) ^ q) (le_of_lt (hrpow_pos (h k / 2) q (hhalf_pos k)))
      (fun μ hμ => hpt3 k q hq0 hq2 hqs μ hμ)) ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ d)
    exact Real.rpow_le_rpow (le_of_lt (hhalf_pos k)) (by linarith [hh_pos k]) (le_of_lt hq0)
  have hvertex_two : ∀ (k : Fin d),
      |∑ ν : Fin d → DiffSign, (∏ j, DiffSign.weight (ν j)) *
        f (fun j => x0 j + (match ν j with
          | DiffSign.neg => (-1 : ℝ)
          | DiffSign.zero => (0 : ℝ)
          | DiffSign.pos => (1 : ℝ)) * (h j / 2))|
        ≤ (2 : ℝ) ^ d * (h k) ^ (2 : ℝ) := by
    intro k
    exact hvertex_one k 2 (by norm_num) (by norm_num) htwo_lt_s







































  have hmain : |∑ ν : Fin d → DiffSign,
        (∏ k, DiffSign.weight (ν k)) *
          f (fun k => x0 k +
            (match ν k with
              | DiffSign.neg => (-1 : ℝ)
              | DiffSign.zero => (0 : ℝ)
              | DiffSign.pos => (1 : ℝ)) * (h k / 2))|
      ≤ (2 : ℝ) ^ d * ∏ k, (h k) ^ (beta k) := by
    classical
    by_cases htriv : ∏ k, (h k) ^ (beta k) = 1
    · rw [htriv, mul_one]
      simpa only [hV] using hvertex0
    · by_cases hsingle : ∃ k₀ : Fin d, 0 < beta k₀ ∧
          ∀ k : Fin d, k ≠ k₀ → (beta k = 0 ∨ h k = 1)
      · obtain ⟨k₀, hbpos, hrest⟩ := hsingle
        have hprod : (∏ k, (h k) ^ (beta k)) = (h k₀) ^ (beta k₀) := by
          have hstep : ∀ k : Fin d,
              (h k) ^ (beta k) = if k = k₀ then (h k) ^ (beta k) else 1 := by
            intro k
            by_cases hk : k = k₀
            · rw [if_pos hk]
            · have hone : (h k) ^ (beta k) = 1 := by
                rcases hrest k hk with hb | hh
                · rw [hb, Real.rpow_zero]
                · rw [hh]; simp
              rw [if_neg hk, hone]
          rw [Finset.prod_congr rfl (fun k _ => hstep k)]
          simpa using Finset.prod_ite_eq' (Finset.univ : Finset (Fin d)) k₀
            (fun k => (h k) ^ (beta k))
        rw [hprod]
        exact hvertex_one k₀ (beta k₀) hbpos (hbeta_le_two k₀) (hbeta_lt_s k₀)
      · have hchild := statopia_math_node_1176363309_568cc16d d hd s hs f ⟨hP1, hP2, hP3⟩
          h hh_pos hh_le_one x0 hx0_lower hx0_upper (Finset.univ : Finset (Fin d)) beta
          (fun k _ => hbeta_nonneg k) (fun k _ => hbeta_le_two k) (le_of_lt hbeta_sum_lt)
        simpa using hchild


  exact hmain
  /- @proof-region region.target-node.session.2e596f07544cdf00 end -/

end
end Statlib.Imported

