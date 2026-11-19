import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_2103601645_98d54ee1_fa1968c9
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_b1ab1b162d0249eeb48d

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207


open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN.FNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN.FNNRep))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.FNNRep
open PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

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
theorem statopia_math_node_32238878_1101724b : ∀ (d : ℕ) (hd : 2≤d) (s : ℝ) (hs : (d:ℝ)/2+1<s)
    (f : (Fin d → ℝ) → ℝ)
    (hf : ContDiffOn ℝ ((smoothOrder s : ℕ∞) : WithTop ℕ∞) f (unitCube d) ∧
      (∀ w : Fin d → ℕ,(∑ j : Fin d,w j) ≤ smoothOrder s →
        ∀ x∈unitCube d,|mixedPartial d w f x| ≤ 1) ∧
      (∀ w : Fin d → ℕ,(∑ j : Fin d,w j)=smoothOrder s →
        ∀ x∈unitCube d,∀ y∈unitCube d,x≠y →
          |mixedPartial d w f x-mixedPartial d w f y| ≤
            (1:ℝ)*Real.rpow (euclidNorm (x-y)) (s-(smoothOrder s:ℝ))))
    (kappa : ℝ) (hk : 0<kappa) (hkz : kappa<zetaExp d s)
    (A : Finset (Fin d)) (lev : Fin d → ℕ),
    0<cLambda d A lev kappa ∧
    0≤dEnvelope d A lev f/cLambda d A lev kappa ∧
    dEnvelope d A lev f/cLambda d A lev kappa ≤ (2:ℝ)^d ∧
    (2≤A.card → ∀ (e : Fin A.card ≃ {k : Fin d // k∈A}) (q : Fin A.card),
      (dEnvelope d A lev f/cLambda d A lev kappa)^2 ≤
        ((2:ℝ)^A.card)^2*(hScale (lev (e q).val))^2*
          ∏ i : Fin A.card,hScale (lev (e i).val)) ∧
    (A.card=1 → ∀ k : Fin d,k∈A →
      (dEnvelope d A lev f/cLambda d A lev kappa)^2 ≤ 4*(hScale (lev k))^3) := by
  /- @proof-region region.target-node.session.8e4290cc7f5fc0dc begin -/
  classical
  have zero_finite_envelope_normalized_square : ∀ (r : ℕ) (s : Finset (Fin r)) (h : Fin r → ℝ) (hh : ∀ k, 0 < h k) (hle : ∀ k, h k ≤ 1)
    (E C zeta kappa : ℝ) (hE : 0 ≤ E) (hC : 0 ≤ C) (hkz : kappa ≤ zeta)
    (hEnv : ∀ q : Fin r, q∈s →
      E ≤ C * (h q) ^ (3/2+zeta : ℝ) *
        ∏ u ∈ s.erase q, (h u) ^ (1/2+zeta : ℝ)),
    ∀ q : Fin r, q∈s →
      (E / (∏ k ∈ s, (h k)^kappa))^2 ≤
        C^2 * (h q)^2 * ∏ k ∈ s, h k := by
    intro r s h hh hle E C zeta kappa hE hC hkz hEnv
    classical
    let P : ℝ := ∏ k ∈ s, (h k)^kappa
    have hP : 0 < P := Finset.prod_pos (fun k _ => Real.rpow_pos_of_pos (hh k) _)
    intro q hq
    let Q : ℝ := (h q)^(3/2:ℝ) * ∏ u ∈ s.erase q, (h u)^(1/2:ℝ)
    have hQ : 0 ≤ Q := mul_nonneg (Real.rpow_nonneg (hh q).le _)
      (Finset.prod_nonneg (fun k _ => Real.rpow_nonneg (hh k).le _))
    have hFact : C * (h q)^(3/2+zeta:ℝ) *
        (∏ u ∈ s.erase q, (h u)^(1/2+zeta:ℝ)) =
        (C * Q) * (∏ k ∈ s, (h k)^zeta) := by
      simp_rw [Real.rpow_add (hh _)]
      rw [Finset.prod_mul_distrib]
      rw [← Finset.mul_prod_erase s (fun k : Fin r => (h k)^zeta) hq]
      dsimp only [Q]
      ring
    have hZ : (∏ k ∈ s, (h k)^zeta) ≤ P :=
      Finset.prod_le_prod (fun k _ => Real.rpow_nonneg (hh k).le _)
        (fun k _ => Real.rpow_le_rpow_of_exponent_ge (hh k) (hle k) hkz)
    have hB : E / P ≤ C * Q := by
      apply (div_le_iff₀ hP).2
      calc
        E ≤ C * (h q)^(3/2+zeta:ℝ) *
            (∏ u ∈ s.erase q, (h u)^(1/2+zeta:ℝ)) := hEnv q hq
        _ = (C * Q) * (∏ k ∈ s, (h k)^zeta) := hFact
        _ ≤ (C * Q) * P := mul_le_mul_of_nonneg_left hZ (mul_nonneg hC hQ)
    have hQsq : Q^2 = (h q)^2 * ∏ k ∈ s, h k := by
      have hp : ∀ k : Fin r, ((h k)^(1/2:ℝ))^2 = h k := by
        intro k
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (hh k).le]
        norm_num
      have hqp : ((h q)^(3/2:ℝ))^2 = (h q)^3 := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (hh q).le]
        norm_num
      dsimp only [Q]
      rw [mul_pow, hqp, ← Finset.prod_pow]
      simp_rw [hp]
      rw [← Finset.mul_prod_erase s h hq]
      ring
    change (E/P)^2 ≤ _
    calc
      (E/P)^2 ≤ (C*Q)^2 := (sq_le_sq₀ (div_nonneg hE hP.le) (mul_nonneg hC hQ)).2 hB
      _ = C^2 * (h q)^2 * ∏ k ∈ s,h k := by rw [mul_pow,hQsq]; ring
  have zero_active_prod_reindex : ∀ {M : Type} [CommMonoid M]
    (d : ℕ) (A : Finset (Fin d)) (e : Fin A.card ≃ {k : Fin d // k∈A}) (f : Fin d → M),
    (∏ i : Fin A.card,f (e i).val) = ∏ k∈A,f k := by
    intro M _ d A e f
    classical
    letI : Fintype {k : Fin d // k∈A} := Subtype.fintype (fun k => k∈A)
    calc
      (∏ i : Fin A.card,f (e i).val) = ∏ a : {k : Fin d // k∈A},f a.val := e.prod_comp (fun a : {k : Fin d // k∈A} => f a.val)
      _ = ∏ k∈A,f k := (Finset.prod_subtype A (fun _ => Iff.rfl) f).symm
  have zero_active_envelope_budget : ∀ (d : ℕ) (A : Finset (Fin d)) (lev : Fin d → ℕ)
    (e : Fin A.card ≃ {k : Fin d // k∈A})
    (E C zeta kappa : ℝ) (hE : 0 ≤ E) (hC : 0 ≤ C) (hkz : kappa ≤ zeta)
    (hEnv : ∀ q : Fin d,q∈A → E ≤ C*(hScale (lev q))^(3/2+zeta:ℝ)*
      ∏ k∈A.erase q,(hScale (lev k))^(1/2+zeta:ℝ)),
    0 < cLambda d A lev kappa ∧
    ∀ q : Fin A.card,(E/cLambda d A lev kappa)^2 ≤
      C^2*(hScale (lev (e q).val))^2*∏ k : Fin A.card,hScale (lev (e k).val) := by
    intro d A lev e E C zeta kappa hE hC hkz hEnv
    have hh : ∀ k : Fin d,0 < hScale (lev k) := by
      intro k
      unfold hScale
      positivity
    have hle : ∀ k : Fin d,hScale (lev k) ≤ 1 := by
      intro k
      unfold hScale
      have hpow : (1:ℝ) ≤ (2:ℝ)^(lev k) := one_le_pow₀ (by norm_num)
      exact inv_le_one_of_one_le₀ hpow
    constructor
    · unfold cLambda
      exact Finset.prod_pos (fun k _ => Real.rpow_pos_of_pos (hh k) _)
    · intro q
      have hhq := zero_finite_envelope_normalized_square d A (fun k => hScale (lev k))
        hh hle E C zeta kappa hE hC hkz hEnv (e q).val (e q).property
      rw [← zero_active_prod_reindex d A e (fun k => hScale (lev k))] at hhq
      exact hhq
  have zero_active_coefficient_bounds : ∀ (d : ℕ) (A : Finset (Fin d)) (lev : Fin d → ℕ)
    (f : (Fin d → ℝ) → ℝ) (c : ℝ) (hc : 0<c),
    0 ≤ dEnvelope d A lev f/c ∧
    ∀ (eps : Fin d → Fin 2) (a : ((k : Fin d) → Fin (2^levEff d A lev k))),
      |mixedCenterDiff d A lev f (epsVal eps) (fun k => (a k).val)/c| ≤ dEnvelope d A lev f/c := by
    intro d A lev f c hc
    classical
    let S : Set ℝ := {r : ℝ | ∃ (eps : Fin d → Fin 2)
      (a : ((k : Fin d) → Fin (2^levEff d A lev k))),
        r=|mixedCenterDiff d A lev f (epsVal eps) (fun k => (a k).val)|}
    have hfinite : S.Finite := by
      have heq : S = Set.range (fun p : (Fin d → Fin 2) × ((k : Fin d) → Fin (2^levEff d A lev k)) =>
        |mixedCenterDiff d A lev f (epsVal p.1) (fun k => (p.2 k).val)|) := by
        ext r
        constructor
        · rintro ⟨eps,a,rfl⟩
          exact ⟨(eps,a),rfl⟩
        · rintro ⟨⟨eps,a⟩,rfl⟩
          exact ⟨eps,a,rfl⟩
      rw [heq]
      exact Set.finite_range _
    constructor
    · exact div_nonneg (Real.sSup_nonneg (by rintro r ⟨eps,a,rfl⟩;exact abs_nonneg _)) hc.le
    · intro eps a
      rw [abs_div,abs_of_pos hc]
      apply div_le_div_of_nonneg_right _ hc.le
      exact le_csSup hfinite.bddAbove (show |mixedCenterDiff d A lev f (epsVal eps) (fun k => (a k).val)| ∈ S from ⟨eps,a,rfl⟩)
  have zero_empty_centered_difference : ∀ (d : ℕ) (lev : Fin d → ℕ)
    (f : (Fin d → ℝ) → ℝ) (eps : Fin d → ℝ) (a : Fin d → ℕ),
    mixedCenterDiff d ∅ lev f eps a = f eps := by
    intro d lev f eps a
    classical
    unfold mixedCenterDiff
    rw [Finset.sum_eq_single (fun _ : Fin d => (0:Fin 3))]
    · simp
    · intro nu _ hnu
      have hcoord : ∃ k : Fin d,nu k≠0 := by
        by_contra hh
        apply hnu
        funext k
        exact not_not.mp (not_exists.mp hh k)
      obtain ⟨k,hk⟩ := hcoord
      have hz : (∏ j : Fin d,if nu j=0 then (1:ℝ) else 0)=0 :=
        Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
      simp only [Finset.notMem_empty,ite_false,hz,zero_mul]
    · simp
  have zero_empty_envelope_bound : ∀ (d : ℕ) (lev : Fin d → ℕ)
    (f : (Fin d → ℝ) → ℝ) (hf : ∀ eps : Fin d → Fin 2,|f (epsVal eps)| ≤ 1),
    dEnvelope d ∅ lev f ≤ 1 := by
    intro d lev f hf
    unfold dEnvelope
    apply Real.sSup_le _ zero_le_one
    rintro r ⟨eps,a,rfl⟩
    rw [zero_empty_centered_difference]
    exact hf eps
  have zero_single_active_normalized_square : ∀ (t E kappa : ℝ) (ht : 0 < t) (ht1 : t ≤ 1)
    (hE : 0 ≤ E) (hEbound : E ≤ 2*t^2) (hk : kappa ≤ 1/2),
    (E/t^kappa)^2 ≤ 4*t^3 ∧ (E/t^kappa)^2 ≤ 4*t := by
    intro t E kappa ht ht1 hE hEbound hk
    have htk : 0 < t^kappa := Real.rpow_pos_of_pos ht _
    have hpow : ((t^(3/2:ℝ))^2) = t^3 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ht.le]
      norm_num
    have hEratio : E/t^kappa ≤ 2*t^(3/2:ℝ) := by
      apply (div_le_iff₀ htk).2
      calc
        E ≤ 2*t^2 := hEbound
        _ ≤ 2*t^(3/2+kappa:ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ)≤2)
          rw [← Real.rpow_natCast _ 2]
          exact Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)
        _ = (2*t^(3/2:ℝ))*t^kappa := by rw [Real.rpow_add ht]; ring
    have hfirst : (E/t^kappa)^2 ≤ 4*t^3 := by
      have hsq := (sq_le_sq₀ (div_nonneg hE htk.le)
        (mul_nonneg (by norm_num) (Real.rpow_nonneg ht.le _))).2 hEratio
      simpa only [mul_pow,hpow,show (2:ℝ)^2=4 by norm_num] using hsq
    refine ⟨hfirst,hfirst.trans ?_⟩
    have ht2 : t^2 ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left ht2 ht.le]
  intro d hd s hs f hf kappa hk hkz A lev
  classical
  obtain ⟨Cs,hCs,hSource⟩ := statopia_math_node_2103601645_98d54ee1 d hd s hs kappa hk hkz
  obtain ⟨⟨hStrong,hWeak⟩,hSumE,hSumC,hVertices,hEndpoints⟩ := hSource 1 (by norm_num) f hf
  have hh : ∀ k : Fin d,0<hScale (lev k) := by intro k;unfold hScale;positivity
  have hle : ∀ k : Fin d,hScale (lev k)≤1 := by
    intro k
    unfold hScale
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hcpos : 0<cLambda d A lev kappa := by
    unfold cLambda
    exact Finset.prod_pos (fun k _ => Real.rpow_pos_of_pos (hh k) _)
  have hEnn : 0≤dEnvelope d A lev f := by
    unfold dEnvelope
    apply Real.sSup_nonneg
    rintro r ⟨eps,a,rfl⟩
    exact abs_nonneg _
  refine ⟨hcpos,div_nonneg hEnn hcpos.le,?_,?_,?_⟩
  · by_cases hA:A.Nonempty
    · have hp : (∏ k∈A,(hScale (lev k))^(1/2+zetaExp d s-kappa:ℝ))≤1 :=
        Finset.prod_le_one (fun k _ => Real.rpow_nonneg (hh k).le _)
          (fun k _ => Real.rpow_le_one (hh k).le (hle k) (by linarith))
      exact (hWeak A lev hA).trans (by simpa using mul_le_mul_of_nonneg_left hp (show (0:ℝ)≤(2:ℝ)^d by positivity))
    · have hAz : A=∅ := Finset.not_nonempty_iff_eq_empty.mp hA
      subst A
      have he := zero_empty_envelope_bound d lev f hVertices
      simpa only [cLambda,Finset.prod_empty,div_one] using
        he.trans (one_le_pow₀ (by norm_num : (1:ℝ)≤2))
  · intro hcard e q
    have hA:A.Nonempty := Finset.card_pos.mp (by omega)
    exact (zero_active_envelope_budget d A lev e (dEnvelope d A lev f) ((2:ℝ)^A.card)
      (zetaExp d s) kappa hEnn (by positivity) hkz.le
        ((hStrong A lev hA).2 hcard)).2 q
  · intro hcard k hkA
    have hA:A.Nonempty := ⟨k,hkA⟩
    have hE := (hStrong A lev hA).1 hcard k hkA
    have hAsingle : A={k} := by
      obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hcard
      rw [ha] at hkA
      have hka:k=a := Finset.mem_singleton.mp hkA
      simpa only [hka] using ha
    have hcEq : cLambda d A lev kappa=(hScale (lev k))^kappa := by rw [hAsingle];simp [cLambda]
    have hzle : zetaExp d s≤1/4 := by
      unfold zetaExp
      linarith [min_le_left (1/2:ℝ) ((s-(d:ℝ)/2-1)/(d:ℝ))]
    rw [hcEq]
    exact (zero_single_active_normalized_square (hScale (lev k)) (dEnvelope d A lev f)
      kappa (hh k) (hle k) hEnn hE (by linarith)).1
  /- @proof-region region.target-node.session.8e4290cc7f5fc0dc end -/

end

end Statlib.Imported

