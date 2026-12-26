import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.Vocabulary
import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.Base
import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.ProvedNodes.Node_14305171_52567d2d_47e886e6
import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.ProvedNodes.Node_1582316309_8de858a7_28363092
import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.ProvedNodes.Node_2086410391_c1aa57f1_314c59b6
import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.ProvedNodes.Node_2188029798_53678145_551200dc
import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.ProvedNodes.Node_462958645_9af1a682_4960964f
import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.ExternalNodes.Node_511f3608aa064022af64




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
theorem interpolation_product_branches_e694362d : ∀ (d : ℕ) (hd : 2 ≤ d),
    ∃ B : ℝ, 1 ≤ B ∧
      ∀ H : ℝ, 1 ≤ H →
        ∃ Gamma : ℝ, 1 ≤ Gamma ∧
          ∀ M : ℕ, 1 ≤ M →
            let rho (e : Fin 2) (t : ℝ) : ℝ := if e = 0 then 1 - t else t
            let rate : ℝ := Real.rpow 2 (-(2 * (M : ℝ)))
            (∀ w : (Fin d → Fin 2) → ℝ,
              (∀ eps : Fin d → Fin 2, |w eps| ≤ 1) →
              let F0 (x : UnitCube d) : ℝ :=
                ∑ eps : Fin d → Fin 2, w eps * ∏ i : Fin d, rho (eps i) (x i : ℝ)
              ∃ (L : ℕ) (Phi : (Fin d → ℝ) → ℝ),
                (L : ℝ) ≤ B * ((M : ℝ) + 1) ∧
                Phi ∈ SSNN d L (11 * d * 2 ^ d) Gamma ∧
                ∀ x : UnitCube d, |Phi (fun i => (x i : ℝ)) - F0 x| ≤ B * rate) ∧
            (∀ A : Finset (Fin d), A.Nonempty →
              let r : ℕ := A.card
              let active : Fin r ↪o Fin d := A.orderEmbOfFin rfl
              let Inactive := {i : Fin d // i ∉ A}
              ∀ K : Fin r → ℕ, (∀ q : Fin r, 0 < K q) →
                let h (q : Fin r) : ℝ := 1 / (K q : ℝ)
                let Q : ℕ := ∏ q : Fin r, K q
                let Bgeom (q : Fin r) : ℝ := Real.rpow (h q) (3 / 2 : ℝ) / 2
                let T (q : Fin r) (a : Fin (K q)) (t : ℝ) : ℝ :=
                  (2 / h q) * max 0 (h q / 2 - |t - ((a.val : ℝ) + 1 / 2) * h q|)
                ∀ (E : ℝ) (b : (Inactive → Fin 2) → ((q : Fin r) → Fin (K q)) → ℝ),
                  0 < E →
                  (∀ (eps : Inactive → Fin 2) (a : (q : Fin r) → Fin (K q)),
                    |b eps a| ≤ E) →
                  E ≤ H →
                  (∀ q : Fin r, (Q : ℝ) * E ^ (2 : ℕ) / h q ^ (2 : ℕ) ≤ H) →
                  (∀ q : Fin r, 1 ≤ q.val → E / Bgeom q ≤ H) →
                  let F (x : UnitCube d) : ℝ :=
                    ∑ eps : Inactive → Fin 2,
                      (∏ i : Inactive, rho (eps i) (x i.val : ℝ)) *
                        (∑ a : (q : Fin r) → Fin (K q),
                          b eps a * ∏ q : Fin r, T q (a q) (x (active q) : ℝ))
                  ∃ (L : ℕ) (Phi : (Fin d → ℝ) → ℝ),
                    (L : ℝ) ≤ B * ((Q : ℝ) + ((M : ℝ) + 1)) ∧
                    Phi ∈ SSNN d L (11 * d * 2 ^ d) Gamma ∧
                    ∀ x : UnitCube d, |Phi (fun i => (x i : ℝ)) - F x| ≤ B * E * rate) := by
  /- @proof-region region.target-node.session.00a29b746f1c45f0 begin -/
  classical
  intro d hd
  let m := ⌈Real.logb 2 (d : ℝ)⌉₊
  let C : ℝ := 6 * ((2 : ℝ) ^ m - 1)
  let G : ℝ := (3 * Real.sqrt (2 * Real.exp 1)) ^ m
  have hprod := (PaperProofTasks.job_paper_5cbf54c33f7b48a6aa1cd03f24959f2d.Statlib.Imported.paper_5cbf54c33f7b48a6aa1cd03f24959f2d d hd).2
  have productNet (M : ℕ) (hM : 1 ≤ M) :
      ∃ N : ReLUNet d (m * M), 0 < m * M ∧
        (∀ k : Fin (m * M + 2), N.p k.val ≤ 10 * d) ∧ N.ssnp ≤ G ∧
        ∀ x : UnitCube d,
          |N.eval (fun i => (x i : ℝ)) - ∏ i, (x i : ℝ)| ≤
            C * Real.rpow 2 (-(2 * (M : ℝ))) := by
    obtain ⟨f, hf, herr⟩ := hprod M hM
    obtain ⟨hL, _, N, hW, hG, rfl⟩ := hf
    let P : ReLUNet d (m * M) :=
      ⟨N.p, N.inputWidth, N.outputWidth, N.positiveWidth, N.weight, N.bias⟩
    have hhidden (x : Fin d → ℝ) (k : ℕ) (hk : k ≤ m * M) :
        P.hiddenEval x k hk = N.hiddenEval x k hk := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [ReLUNet.hiddenEval]
        rw [PaperProofTasks.job_paper_5cbf54c33f7b48a6aa1cd03f24959f2d.Statlib.Imported.HolderApprox.ReLUNet.hiddenEval]
        rw [ih (by omega)]
        rfl
    have hev (x : Fin d → ℝ) : P.eval x = N.eval x := by
      unfold ReLUNet.eval
      rw [hhidden]
      rfl
    have hnorm : P.ssnp = N.ssnp := by
      unfold ReLUNet.ssnp
      unfold PaperProofTasks.job_paper_5cbf54c33f7b48a6aa1cd03f24959f2d.Statlib.Imported.HolderApprox.ReLUNet.ssnp
      apply Finset.prod_congr rfl
      intro k hk
      unfold ReLUNet.layerSSNP
      unfold PaperProofTasks.job_paper_5cbf54c33f7b48a6aa1cd03f24959f2d.Statlib.Imported.HolderApprox.ReLUNet.layerSSNP
      congr 1
      ext a
      constructor <;> rintro ⟨I, J, hI, hJ, ha⟩
      · refine ⟨I, J, ?_, ?_, ?_⟩
        · cases k with
          | mk k hk => cases k <;> exact hI
        · cases k with
          | mk k hk => cases k <;> exact hJ
        · exact ha
      · refine ⟨I, J, ?_, ?_, ?_⟩
        · cases k with
          | mk k hk => cases k <;> exact hI
        · cases k with
          | mk k hk => cases k <;> exact hJ
        · exact ha
    refine ⟨P, hL, hW, hnorm.trans_le hG, ?_⟩
    intro x
    rw [hev]
    change _ ≤ 6 * ((2 : ℝ) ^ ⌈Real.logb 2 (d : ℝ)⌉₊ - 1) *
      (2 : ℝ) ^ (-(2 * (M : ℝ)))
    have he : (-(2 * (M : ℝ))) = (((-(2 * (M : ℤ))) : ℤ) : ℝ) := by push_cast; ring
    rw [he, Real.rpow_intCast]
    exact (herr x).1
  have compose := split_representation_operations_8de858a7.1
  let S : ℕ := 2 ^ d
  have hS : 1 ≤ S := by
    have : 0 < S := by dsimp [S]; positivity
    omega
  have hd0 : 0 < d := by omega
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
  have hG : 0 ≤ G := by dsimp [G]; positivity
  let B : ℝ := 1 + (m : ℝ) + (2 * (d : ℝ) + 8) + (S : ℝ) * C
  have hBm : (m : ℝ) ≤ B := by dsimp [B]; nlinarith
  have hBd : 2 * (d : ℝ) + 8 ≤ B := by dsimp [B]; nlinarith
  have hBC : (S : ℝ) * C ≤ B := by dsimp [B]; nlinarith
  refine ⟨B, by dsimp [B]; nlinarith, ?_⟩
  intro H hH
  let scanCost := (d : ℝ) * ((S : ℝ) + 1) * Real.exp ((d : ℝ) + (2 * (d : ℝ) + 4) * H)
  let Pcost := (d : ℝ) * (S : ℝ) * (S : ℝ) * H * G
  have hscanCost : 1 ≤ scanCost := by
    have h1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    have h2 : (1 : ℝ) ≤ (S : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) S]
    have h3 : 1 ≤ Real.exp ((d : ℝ) + (2 * (d : ℝ) + 4) * H) := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by positivity)
    dsimp [scanCost]
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2),
      mul_nonneg (show 0 ≤ (d : ℝ) * ((S : ℝ) + 1) by positivity) (sub_nonneg.mpr h3)]
  have hPcost_nonneg : 0 ≤ Pcost := by dsimp [Pcost]; positivity
  let Gamma := 1 + Pcost * scanCost
  have hGamma : 1 ≤ Gamma := by
    dsimp [Gamma]
    linarith [mul_nonneg hPcost_nonneg (show 0 ≤ scanCost by linarith)]
  refine ⟨Gamma, hGamma, ?_⟩
  intro M hM rho rate
  obtain ⟨N, hL, hW, hNG, hNerr⟩ := productNet M hM
  have hrate : 0 ≤ rate := by dsimp [rate]; positivity
  have lanes := weighted_affine_product_lanes_c1aa57f1 d
  have hrho (e : Fin 2) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      rho e t ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp [rho]
    split_ifs
    · exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
    · exact ht
  have rend (e : Fin 2) (t : ℝ) :
      (if e = 0 then -1 else 1) * t + (if e = 0 then 1 else 0) = rho e t := by
    by_cases he : e = 0 <;> simp [rho, he] <;> ring
  have hMW : 10 * d * S ≤ 11 * d * S := by gcongr; decide
  have hdW : d ≤ 11 * d * S := by nlinarith
  have errdepth : ((m * M : ℕ) : ℝ) ≤ B * ((M : ℝ) + 1) := by
    push_cast
    exact (mul_le_mul_of_nonneg_right hBm (by positivity)).trans
      (mul_le_mul_of_nonneg_left (by linarith) (by linarith [hBm, Nat.cast_nonneg (α := ℝ) m]))
  constructor
  · intro w hw F0
    let e : (Fin d → Fin 2) ≃ Fin S := (Fintype.equivFin _).trans
      (finCongr (by simp [S]))
    obtain ⟨P, hPW, hPG, hPerr⟩ := lanes d (m * M) hd0 hd0 hL N G (C * rate) hG
      (mul_nonneg hC hrate) hW hNG hNerr (fun _ i => i)
      (fun j i => if e.symm j i = 0 then -1 else 1)
      (fun j i => if e.symm j i = 0 then 1 else 0) (fun j => w (e.symm j))
      1 1 (by norm_num) (by norm_num) (fun j => hw _) (by intro j i; dsimp only; split_ifs <;> norm_num)
    refine ⟨m * M, P.eval, errdepth, ⟨hL, by linarith, P, ?_, ?_, rfl⟩, ?_⟩
    · intro k
      exact (hPW k).trans (max_le hdW hMW)
    · apply hPG.trans
      have hPC : (d : ℝ) * (S : ℝ) * (S : ℝ) * 1 * G ≤ Pcost := by
        dsimp [Pcost]
        calc
          _ = ((d : ℝ) * S * S * G) * 1 := by ring
          _ ≤ ((d : ℝ) * S * S * G) * H := mul_le_mul_of_nonneg_left hH (by positivity)
          _ = _ := by ring
      exact hPC.trans (by dsimp [Gamma]; nlinarith [mul_nonneg hPcost_nonneg (sub_nonneg.mpr hscanCost)])
    · intro x
      have hh := hPerr (fun i => (x i : ℝ)) (fun j i => by dsimp only; rw [rend]; exact hrho _ _ (x i).2)
      change |P.eval (fun i => (x i : ℝ)) - (∑ j : Fin S, w (e.symm j) *
        ∏ i : Fin d, ((if e.symm j i = 0 then -1 else 1) * (x i : ℝ) +
          (if e.symm j i = 0 then 1 else 0)))| ≤ (S : ℝ) * 1 * (C * rate) at hh
      simp only [rend] at hh
      have hf : (∑ j : Fin S, w (e.symm j) * ∏ i, rho (e.symm j i) (x i : ℝ)) = F0 x :=
        Fintype.sum_equiv e.symm _ _ (fun j => rfl)
      rw [hf] at hh
      exact hh.trans (by rw [mul_one, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hBC hrate)
  · intro A hA r active Inactive K hK h Q Bgeom T E b hE hb hEH hQ hGeom F
    have hr0 : 0 < r := Finset.card_pos.mpr hA
    have hrd : r ≤ d := by simpa [r] using Finset.card_le_univ A
    let J := Fin (r - 1)
    let first : Fin r := ⟨0, hr0⟩
    let outer (j : J) : Fin r := ⟨j.val + 1, by have hj : j.val < r - 1 := j.isLt; omega⟩
    let Trace := Inactive → Fin 2
    let Parity := J → Fin 2
    let Out := (Parity × Fin 2) ⊕ (J × Fin 2)
    let q := if r = 1 then 3 else Fintype.card Out
    let oi (o : Out) : Fin q := if hr1 : r = 1 then
      Fin.cast (if_pos hr1).symm (match o with
        | Sum.inl (_, s) => ⟨s.val, by have hs := s.isLt; omega⟩
        | Sum.inr _ => 2)
      else Fin.cast (if_neg hr1).symm (Fintype.equivFin Out o)
    let tw := max 9 (2 ^ r + 4 * r - 1)
    let X (x : UnitCube d) : UnitCube r := fun j => x (active j)
    have hh (j : Fin r) : 0 < h j := by
      have hk : 0 < (K j : ℝ) := by exact_mod_cast hK j
      dsimp [h]
      positivity
    have hbg (j : Fin r) : 0 < Bgeom j := by
      change 0 < Real.rpow (h j) (3 / 2 : ℝ) / 2
      exact div_pos (Real.rpow_pos_of_pos (hh j) _) (by norm_num)
    have hQpos : 0 < Q := by dsimp [Q]; exact Finset.prod_pos (fun j _ => hK j)
    let R := Real.exp ((d : ℝ) + (2 * (d : ℝ) + 4) * H)
    have hR : 1 ≤ R := by
      dsimp [R]
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by positivity)
    have scanners : ∃ (n : ℕ) (g : Fin (n + 1) → ℝ),
        n ≤ (2 * d + 8) * Q ∧
        (∀ k, 0 ≤ g k) ∧ (∏ k, g k) ≤ R ∧
        ∃ V : Trace → VectorReLUNet r q n,
          (∀ e, (V e).width ≤ tw) ∧
          (∀ e k, (V e).layerSSNP k ≤ g k) ∧
          ∀ e (y : UnitCube r),
            let z := (V e).eval (fun j => (y j : ℝ))
            (∀ (tau : Parity) (s : Fin 2), z (oi (Sum.inl (tau, s))) ∈ Set.Icc (0 : ℝ) E) ∧
            (∀ (j : J) (s : Fin 2), z (oi (Sum.inr (j, s))) ∈ Set.Icc (0 : ℝ) (Bgeom (outer j))) ∧
            (∑ a : (j : Fin r) → Fin (K j), b e a * ∏ j : Fin r, T j (a j) (y j : ℝ)) =
              ∑ tau : Parity, (z (oi (Sum.inl (tau, 0))) - z (oi (Sum.inl (tau, 1)))) *
                ∏ j : J, z (oi (Sum.inr (j, tau j))) / Bgeom (outer j) := by
      by_cases hr : 2 ≤ r
      · obtain ⟨n, g, hn, hg, hgprod, hv⟩ := parity_array_scanner_9af1a682 r hr K hK E hE
        let Qo := ∏ j : J, K (outer j)
        let v (j : Fin r) : ℝ := E ^ 2 / h j ^ 2
        let R2 := ∑ j : J, v (outer j)
        have hv0 (j : Fin r) : 0 ≤ v j := by dsimp [v]; positivity
        have hQo : Qo ≤ Q := by
          let oe : J ↪ Fin r := ⟨outer, by
            intro i j hij
            apply Fin.ext
            have hv := congrArg Fin.val hij
            change i.val + 1 = j.val + 1 at hv
            omega⟩
          change (∏ j : J, K (oe j)) ≤ ∏ j : Fin r, K j
          rw [← Finset.prod_map]
          exact Finset.prod_le_prod_of_subset_of_one_le' (by simp) (fun j _ _ => hK j)
        have hKQ (j : Fin r) : K j ≤ Q :=
          Finset.single_le_prod' (fun i _ => hK i) (Finset.mem_univ j)
        have hsumK : (∑ j : J, K (outer j)) ≤ d * Q := by
          calc
            _ ≤ ∑ _ : J, Q := Finset.sum_le_sum (fun j _ => hKQ _)
            _ = (r-1) * Q := by simp [J]
            _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
        have hdepth : n ≤ (2 * d + 8) * Q := by
          change n ≤ 2 * (∑ j : J, K (outer j)) + 4 * Qo + 4 * Q at hn
          exact hn.trans (by nlinarith)
        have hQv (j : Fin r) : (Q : ℝ) * v j ≤ H := by simpa only [v, mul_div_assoc] using hQ j
        have hQR2 : (Q : ℝ) * R2 ≤ (d : ℝ) * H := by
          rw [show R2 = ∑ j : J, v (outer j) by rfl, Finset.mul_sum]
          calc
            _ ≤ ∑ _ : J, H := Finset.sum_le_sum (fun j _ => hQv _)
            _ = ((r-1 : ℕ) : ℝ) * H := by simp [J, nsmul_eq_mul]
            _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (show r - 1 ≤ d by omega)) (by linarith)
        have hR2 : 0 ≤ R2 := Finset.sum_nonneg (fun j _ => hv0 _)
        have hgeomB : (∏ j : J, Real.rpow (1 + h (outer j)) ((K (outer j) : ℝ) / 2)) ≤ Real.exp (d : ℝ) := by
          have hbnd (j : J) : Real.rpow (1 + h (outer j)) ((K (outer j) : ℝ) / 2) ≤ Real.exp 1 := by
            have hp0 := hh (outer j)
            have hk0 : 0 < (K (outer j) : ℝ) := by exact_mod_cast hK (outer j)
            calc
              _ ≤ (Real.exp (h (outer j))) ^ ((K (outer j) : ℝ) / 2) :=
                Real.rpow_le_rpow (by positivity) (by linarith [Real.add_one_le_exp (h (outer j))]) (by positivity)
              _ = Real.exp (h (outer j) * ((K (outer j) : ℝ) / 2)) := (Real.exp_mul _ _).symm
              _ ≤ _ := by
                apply Real.exp_le_exp.mpr
                dsimp [h]
                field_simp
                linarith
          calc
            _ ≤ ∏ _ : J, Real.exp 1 := Finset.prod_le_prod (fun j _ => by
              change 0 ≤ (1 + h (outer j)) ^ ((K (outer j) : ℝ) / 2)
              have hj := hh (outer j)
              positivity) (fun j _ => hbnd j)
            _ = Real.exp (((r-1 : ℕ) : ℝ) * 1) := by rw [Real.exp_nat_mul]; simp [J]
            _ ≤ _ := Real.exp_le_exp.mpr (by rw [mul_one]; exact_mod_cast (show r - 1 ≤ d by omega))
        have hexp (u : ℝ) (hu : 0 ≤ u) (k : ℕ) : (1 + u) ^ k ≤ Real.exp ((k : ℝ) * u) := by
          rw [Real.exp_nat_mul]
          exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp u]) _
        have hreset : (1 + R2) ^ Qo ≤ Real.exp ((d : ℝ) * H) := by
          apply (hexp R2 hR2 Qo).trans
          exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (by exact_mod_cast hQo) hR2).trans hQR2)
        have hwrite : (1 + 4 * v first + R2) ^ Q ≤ Real.exp (((d : ℝ) + 4) * H) := by
          have he := hexp (4 * v first + R2) (by linarith [hv0 first]) Q
          rw [← add_assoc] at he
          apply he.trans
          exact Real.exp_le_exp.mpr (by nlinarith only [hQR2, hQv first])
        have hmajor : (∏ k, g k) ≤ R := by
          apply hgprod.trans
          change (∏ j : J, Real.rpow (1 + h (outer j)) ((K (outer j) : ℝ) / 2)) *
            (1 + R2) ^ Qo * (1 + 4 * E ^ 2 / h first ^ 2 + R2) ^ Q ≤ R
          rw [mul_div_assoc]
          have hh1 : 0 ≤ (1 + R2) ^ Qo := by positivity
          have hh2 : 0 ≤ (1 + 4 * v first + R2) ^ Q := by have := hv0 first; positivity
          calc
            _ ≤ (Real.exp (d : ℝ) * Real.exp ((d : ℝ) * H)) * Real.exp (((d : ℝ) + 4) * H) :=
              mul_le_mul (mul_le_mul hgeomB hreset hh1 (by positivity)) hwrite hh2 (by positivity)
            _ = R := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [R]; ring
        choose VV hw hl he using fun e : Trace => hv (b e) (hb e)
        have hr1 : r ≠ 1 := by omega
        have hqc : Fintype.card Out = q := (if_neg hr1).symm
        let V' (e : Trace) : VectorReLUNet r q n := hqc ▸ VV e
        have castOut (qq : ℕ) (eq : Fintype.card Out = qq) (D : VectorReLUNet r (Fintype.card Out) n) :
            let D' : VectorReLUNet r qq n := eq ▸ D
            D'.width = D.width ∧ (∀ k, D'.layerSSNP k = D.layerSSNP k) ∧
              ∀ x i, D'.eval x (Fin.cast eq i) = D.eval x i := by
          subst qq
          exact ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩
        refine ⟨n, g, hdepth, hg, hmajor, V', ?_, ?_, ?_⟩
        · intro e
          exact (castOut q hqc (VV e)).1.trans_le ((hw e).trans (le_max_right _ _))
        · intro e k
          exact ((castOut q hqc (VV e)).2.1 k).trans_le (hl e k)
        · intro e y
          have hv := he e y
          have hcast (o : Out) : (V' e).eval (fun j => (y j : ℝ)) (oi o) =
              (VV e).eval (fun j => (y j : ℝ)) (Fintype.equivFin Out o) := by
            simp only [oi, dif_neg hr1]
            exact (castOut q hqc (VV e)).2.2 _ _
          dsimp only
          simp only [hcast]
          exact ⟨fun tau s => by fin_cases s; exact (hv.1 tau).1; exact (hv.1 tau).2, hv.2.1, hv.2.2⟩
      · have hr1 : r = 1 := by omega
        have uniq (j : Fin r) : j = first := by
          apply Fin.ext
          have hj := j.isLt
          change j.val = 0
          omega
        letI : Unique (Fin r) := ⟨⟨first⟩, uniq⟩
        letI : IsEmpty J := ⟨fun j => by have hj : j.val < r - 1 := j.isLt; omega⟩
        letI : Unique Parity := ⟨⟨fun _ => 0⟩, fun _ => funext fun j => isEmptyElim j⟩
        let k := K first
        have hk : 0 < k := hK first
        have hkQ : Q = k := by simp [Q, Fintype.prod_unique, k, show (default : Fin r) = first from rfl]
        let Hk := h first
        have hHk : 0 < Hk := hh first
        let key : Fin k ≃ ((j : Fin r) → Fin (K j)) :=
          { toFun := fun a j => Fin.cast (congrArg K (uniq j).symm) a
            invFun := fun a => a first
            left_inv := fun a => rfl
            right_inv := fun a => by
              funext j
              have h := uniq j
              subst j
              rfl }
        let slope (e : Trace) (a : Fin k) := (2 / Hk) * b e (key a)
        let Vtent (a : Fin k) (x : ℝ) := max 0 (Hk / 2 - |x - ((a.val : ℝ) + 1 / 2) * Hk|)
        let pos (e : Trace) (x : ℝ) := ∑ a : Fin k, max 0 (slope e a) * Vtent a x
        let neg (e : Trace) (x : ℝ) := ∑ a : Fin k, max 0 (-slope e a) * Vtent a x
        have hsn (e : Trace) (a : Fin k) : |slope e a| ≤ (2 / Hk) * E := by
          dsimp [slope]
          rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / Hk)]
          exact mul_le_mul_of_nonneg_left (hb _ _) (by positivity)
        let v := E ^ 2 / Hk ^ 2
        have hv0 : 0 ≤ v := by dsimp [v]; positivity
        let g : Fin (2 * k + 1) → ℝ := fun _ => Real.exp (2 * v)
        have hg1 (i) : 1 ≤ g i := by
          dsimp [g]
          rw [← Real.exp_zero]
          exact Real.exp_le_exp.mpr (by positivity)
        have hgB : (∏ i, g i) ≤ R := by
          have hvH : (k : ℝ) * v ≤ H := by
            simpa only [hkQ, Hk, v, mul_div_assoc] using hQ first
          have hvk : v ≤ (k : ℝ) * v := by
            have h1 : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
            simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 hv0
          have hD : (2 : ℝ) ≤ d := by exact_mod_cast hd
          have hH0 : 0 ≤ H := by linarith
          have hex : 6 * H ≤ (d : ℝ) + (2 * (d : ℝ) + 4) * H := by
            nlinarith [mul_nonneg (sub_nonneg.mpr hD) hH0]
          dsimp [g, R]
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
          apply Real.exp_le_exp.mpr
          push_cast
          linarith only [hvH, hvk, hex]
        have hsqrt (e : Trace) (a : Fin k) (i) : Real.sqrt (1 + slope e a ^ 2) ≤ g i := by
          have hsq : slope e a ^ 2 ≤ 4 * v := by
            have hle := pow_le_pow_left₀ (abs_nonneg _) (hsn e a) 2
            rw [sq_abs] at hle
            convert hle using 1
            dsimp [v]
            ring
          calc
            _ ≤ 1 + 2 * v := (Real.sqrt_le_iff).2 ⟨by linarith, by nlinarith [sq_nonneg v]⟩
            _ ≤ g i := by dsimp [g]; linarith [Real.add_one_le_exp (2 * v)]
        choose D hDw hDg hDe using fun e : Trace => (signed_tent_scan_53678145 k hk (slope e)).2
        let hcq : 3 = q := (if_pos hr1).symm
        let W (e : Trace) : VectorReLUNet r q (2 * k) := hr1.symm ▸ hcq ▸ D e
        have castBoth (r' q' : ℕ) (hr' : 1 = r') (hq' : 3 = q') (net : VectorReLUNet 1 3 (2 * k)) :
            let net' : VectorReLUNet r' q' (2 * k) := hr' ▸ hq' ▸ net
            net'.width = net.width ∧ (∀ i, net'.layerSSNP i = net.layerSSNP i) ∧
              ∀ x j, net'.eval x (Fin.cast hq' j) = net.eval (fun a => x (Fin.cast hr' a)) j := by
          subst r'
          subst q'
          exact ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩
        refine ⟨2 * k, g, ?_, fun i => by linarith [hg1 i], hgB, W, ?_, ?_, ?_⟩
        · rw [hkQ]
          nlinarith
        · intro e
          exact (castBoth r q hr1.symm hcq (D e)).1.trans_le ((hDw e).trans (le_max_left _ _))
        · intro e i
          change (W e).layerSSNP i ≤ g i
          rw [(castBoth r q hr1.symm hcq (D e)).2.1 i]
          have hi := i.isLt
          by_cases hlast : i.val = 2 * k
          · have heq : i = Fin.last (2 * k) := Fin.ext hlast
            exact (heq ▸ (hDg e).2).trans (hg1 i)
          · let a : Fin k := ⟨i.val / 2, by omega⟩
            by_cases hh' : i.val % 2 = 0
            · have heq : i = ⟨2 * a.val, by have ha := a.isLt; omega⟩ := Fin.ext (by dsimp [a]; omega)
              rw [heq]
              exact ((hDg e).1 a).1.trans (hsqrt e a i)
            · have heq : i = ⟨2 * a.val + 1, by have ha := a.isLt; omega⟩ := Fin.ext (by dsimp [a]; omega)
              rw [heq]
              exact ((hDg e).1 a).2.trans (hg1 i)
        · intro e y
          let x : ℝ := y first
          have hy : (fun a : Fin 1 => (y (Fin.cast hr1.symm a) : ℝ)) = ![x] := by
            funext a
            fin_cases a
            have heq : Fin.cast hr1.symm (0 : Fin 1) = first := uniq _
            simpa only [heq] using (show (y first : ℝ) = (![x] : Fin 1 → ℝ) 0 by rfl)
          have hmain : (D e).eval ![x] = ![pos e x, neg e x, x] := hDe e x (y first).2
          have hev (tau : Parity) (s : Fin 2) :
              (W e).eval (fun j => (y j : ℝ)) (oi (Sum.inl (tau, s))) =
                (if s = 0 then pos e x else neg e x) := by
            simp only [oi, dif_pos hr1]
            rw [(castBoth r q hr1.symm hcq (D e)).2.2, hy, hmain]
            fin_cases s <;> rfl
          have hv (a : Fin k) : 0 ≤ Vtent a x := le_max_left _ _
          have hvB (a : Fin k) : Vtent a x ≤ Hk / 2 := by
            exact max_le (by positivity) (by linarith [abs_nonneg (x - ((a.val : ℝ) + 1 / 2) * Hk)])
          have hsupp (a : Fin k) (ha : 0 < Vtent a x) :
              (a.val : ℝ) * Hk < x ∧ x < ((a.val : ℝ) + 1) * Hk := by
            have h' : 0 < Hk / 2 - |x - ((a.val : ℝ) + 1 / 2) * Hk| := by
              change 0 < max 0 _ at ha
              by_contra! h'
              rw [max_eq_left h'] at ha
              exact (lt_irrefl _ ha)
            have ht0 := le_abs_self (x - ((a.val : ℝ) + 1 / 2) * Hk)
            have ht1 := neg_abs_le (x - ((a.val : ℝ) + 1 / 2) * Hk)
            constructor <;> linarith
          have hdisj (a b : Fin k) (hn : b ≠ a) (ha : 0 < Vtent a x) : Vtent b x = 0 := by
            by_contra hno
            have hb' : 0 < Vtent b x := lt_of_le_of_ne (hv b) (Ne.symm hno)
            have hna : b.val ≠ a.val := fun h => hn (Fin.ext h)
            rcases lt_or_gt_of_ne hna with hba | hab
            · have hh : (b.val : ℝ) + 1 ≤ (a.val : ℝ) := by exact_mod_cast (show b.val + 1 ≤ a.val by omega)
              linarith [(hsupp b hb').2, (hsupp a ha).1, mul_le_mul_of_nonneg_right hh hHk.le]
            · have hh : (a.val : ℝ) + 1 ≤ (b.val : ℝ) := by exact_mod_cast (show a.val + 1 ≤ b.val by omega)
              linarith [(hsupp a ha).2, (hsupp b hb').1, mul_le_mul_of_nonneg_right hh hHk.le]
          have hband (c : Fin k → ℝ) (hc0 : ∀ a, 0 ≤ c a) (hcB : ∀ a, c a ≤ (2 / Hk) * E) :
              (∑ a, c a * Vtent a x) ∈ Set.Icc (0 : ℝ) E := by
            refine ⟨Finset.sum_nonneg (fun a _ => mul_nonneg (hc0 a) (hv a)), ?_⟩
            by_cases hx : ∃ a, 0 < Vtent a x
            · obtain ⟨a, ha⟩ := hx
              rw [Finset.sum_eq_single a (fun j _ hj => by rw [hdisj a j hj ha, mul_zero]) (by simp)]
              calc
                _ ≤ ((2 / Hk) * E) * (Hk / 2) := mul_le_mul (hcB a) (hvB a) (hv a) (by positivity)
                _ = E := by field_simp [hHk.ne']
            · have hz (a : Fin k) : Vtent a x = 0 := by
                exact le_antisymm (le_of_not_gt (fun h => hx ⟨a, h⟩)) (hv a)
              simp [hz, hE.le]
          refine ⟨?_, fun j => isEmptyElim j, ?_⟩
          · intro tau s
            rw [hev]
            have hpos : pos e x ∈ Set.Icc (0 : ℝ) E := hband _ (fun _ => le_max_left _ _)
              (fun a => max_le (by positivity) ((le_abs_self _).trans (hsn e a)))
            have hneg : neg e x ∈ Set.Icc (0 : ℝ) E := hband _ (fun _ => le_max_left _ _)
              (fun a => max_le (by positivity) ((neg_le_abs _).trans (hsn e a)))
            split_ifs <;> assumption
          · simp only [hev, if_pos rfl, show (1 : Fin 2) ≠ 0 by decide, if_false, if_true,
              Fintype.prod_empty, mul_one, Fintype.sum_unique]
            have hsum : (∑ a : ((j : Fin r) → Fin (K j)), b e a * ∏ j, T j (a j) (y j : ℝ)) =
                ∑ a : Fin k, slope e a * Vtent a x := by
              apply Fintype.sum_equiv key.symm
              intro a
              rw [Fintype.prod_unique]
              have heq : key.symm a = a first := rfl
              simp only [slope, Equiv.apply_symm_apply]
              rw [heq]
              change b e a * ((2 / Hk) * Vtent (a first) x) = _
              ring
            rw [hsum]
            dsimp only [pos, neg]
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro a _
            by_cases ha : 0 ≤ slope e a
            · rw [max_eq_right ha, max_eq_left (by linarith : -slope e a ≤ 0), zero_mul, sub_zero]
            · rw [max_eq_left (le_of_not_ge ha), max_eq_right (by linarith [lt_of_not_ge ha] : 0 ≤ -slope e a)]
              ring
    obtain ⟨n, g, hnQ, hg0, hgR, V, hVw, hVg, hVe⟩ := scanners
    have hIcard : Fintype.card Inactive = d - r := by
      change Fintype.card {i : Fin d // i ∉ A} = d - r
      rw [Fintype.card_subtype_compl (fun i : Fin d => i ∈ A), Fintype.card_fin]
      congr 1
      exact Fintype.card_coe A
    let t : ℕ := 2 ^ (d - r)
    have ht : 0 < t := by dsimp [t]; positivity
    let tr : Trace ≃ Fin t := (Fintype.equivFin _).trans
      (finCongr (by simp [Trace, t, hIcard]))
    have hq : 0 < q := by
      let i : Fin q := oi (Sum.inl (fun _ => 0, 0))
      exact Nat.zero_lt_of_lt i.isLt
    obtain ⟨P, out, keep, hPW, hPG, hPe⟩ :=
      parallel_scanners_with_carrier_52567d2d d r q t n tw hd0 hr0 hq ht active
        (fun i => V (tr.symm i)) g R (fun _ => hVw _) (fun _ => hVg _) hg0 hgR hR
    let p := t * q + d
    have hp : 0 < p := by dsimp [p]; omega
    have htS : t * 2 ^ r = S := by
      dsimp [t, S]
      rw [← pow_add, Nat.sub_add_cancel hrd]
    have htS' : t ≤ S := by
      have hk : 1 ≤ (2 : ℕ) ^ r := by have : 0 < (2 : ℕ) ^ r := by positivity
                                      omega
      simpa [htS] using Nat.mul_le_mul_left t hk
    have hPcost : P.ssnp ≤ scanCost := by
      apply hPG.trans
      have hn : t * r + d ≤ d * (S + 1) := by
        calc
          _ ≤ S * d + d := Nat.add_le_add_right (Nat.mul_le_mul htS' hrd) _
          _ = _ := by ring
      have hn' : ((t * r + d : ℕ) : ℝ) ≤ (d : ℝ) * ((S : ℝ) + 1) := by exact_mod_cast hn
      exact mul_le_mul_of_nonneg_right hn' (by linarith [hR])
    have hPwide : P.width ≤ 11 * d * S := by
      apply hPW.trans
      dsimp [tw]
      by_cases hmax : 9 ≤ 2 ^ r + 4 * r - 1
      · rw [max_eq_right hmax]
        have hw : t * (2 ^ r + 4 * r - 1) ≤ S + S * (4 * d) := by
          calc
            _ ≤ t * (2 ^ r + 4 * r) := Nat.mul_le_mul_left _ (by omega)
            _ = S + t * (4 * r) := by rw [Nat.mul_add, htS]
            _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul htS' (by omega)) _
        exact (Nat.add_le_add_right hw _).trans (by nlinarith)
      · rw [max_eq_left (by omega)]
        calc
          _ ≤ S * 9 + d := Nat.add_le_add_right (Nat.mul_le_mul_right _ htS') _
          _ ≤ _ := by nlinarith
    have hpw : p ≤ 11 * d * S := by
      change t * q + d ≤ _
      rw [← P.outputWidth]
      exact (Finset.le_sup (f := fun k : Fin (n + 2) => P.p k.val)
        (Finset.mem_univ (Fin.last (n + 1)))).trans hPwide
    let Idx := Unit ⊕ (J ⊕ Inactive)
    let Lane := Trace × (Parity × Fin 2)
    let ix : Idx ≃ Fin d := (Fintype.equivFin _).trans
      (finCongr (by simp [Idx, J, hIcard]; omega))
    let lx : Lane ≃ Fin S := (Fintype.equivFin _).trans
      (finCongr (by
        simp [Lane, Trace, Parity, J, hIcard, S, ← pow_succ, ← pow_add]
        congr 1 <;> omega))
    let row (l : Lane) : Idx → Fin p := fun i => match i with
      | Sum.inl _ => out (tr l.1, oi (Sum.inl l.2))
      | Sum.inr (Sum.inl j) => out (tr l.1, oi (Sum.inr (j, l.2.1 j)))
      | Sum.inr (Sum.inr j) => keep j.val
    let slope (l : Lane) : Idx → ℝ := fun i => match i with
      | Sum.inl _ => 1 / E
      | Sum.inr (Sum.inl j) => 1 / Bgeom (outer j)
      | Sum.inr (Sum.inr j) => if l.1 j = 0 then -1 else 1
    let bias (l : Lane) : Idx → ℝ := fun i => match i with
      | Sum.inr (Sum.inr j) => if l.1 j = 0 then 1 else 0
      | _ => 0
    let wt (l : Lane) : ℝ := if l.2.2 = 0 then E else -E
    let u (z : Fin p → ℝ) (l : Lane) (i : Idx) : ℝ := slope l i * z (row l i) + bias l i
    have hwt (l : Lane) : |wt l| ≤ E := by
      dsimp [wt]
      split_ifs <;> simp [abs_of_pos hE]
    have hslope (l : Lane) (i : Idx) : E * |slope l i| ≤ H := by
      rcases i with _ | (j | j)
      · simp only [slope, abs_of_nonneg (show 0 ≤ 1 / E by positivity)]
        simpa [hE.ne'] using hH
      · change E * |1 / Bgeom (outer j)| ≤ H
        rw [abs_of_nonneg (div_nonneg zero_le_one (hbg _).le), mul_one_div]
        exact hGeom _ (by simp [outer])
      · dsimp only [slope]
        split_ifs <;> simpa using hEH
    obtain ⟨Z, hZW, hZG, hZe⟩ := lanes p (m * M) hd0 hp hL N G (C * rate) hG
      (mul_nonneg hC hrate) hW hNG hNerr (fun j i => row (lx.symm j) (ix.symm i))
      (fun j i => slope (lx.symm j) (ix.symm i)) (fun j i => bias (lx.symm j) (ix.symm i))
      (fun j => wt (lx.symm j)) E H hE (by linarith) (fun _ => hwt _) (fun _ _ => hslope _ _)
    let Z' : VectorReLUNet p 1 (m * M) :=
      ⟨Z.p, Z.inputWidth, Z.outputWidth, Z.positiveWidth, Z.weight, Z.bias⟩
    have scalarize (a l : ℕ) (D : VectorReLUNet a 1 l) :
        let D' : ReLUNet a l := ⟨D.p, D.inputWidth, D.outputWidth, D.positiveWidth, D.weight, D.bias⟩
        D'.ssnp = D.ssnp ∧ ∀ x, D'.eval x = D.eval x 0 := by
      intro D'
      constructor
      · unfold ReLUNet.ssnp VectorReLUNet.ssnp
        apply Finset.prod_congr rfl
        intro k _
        unfold ReLUNet.layerSSNP VectorReLUNet.layerSSNP
        congr 1
        ext z
        rcases k with ⟨k, hk⟩
        cases k <;> rfl
      · intro x
        have hhidden (k : ℕ) (hk : k ≤ l) : D'.hiddenEval x k hk = D.hiddenEval x k hk := by
          induction k with
          | zero => rfl
          | succ k ih =>
            rw [ReLUNet.hiddenEval, VectorReLUNet.hiddenEval, ih (by omega)]
            rfl
        unfold ReLUNet.eval VectorReLUNet.eval
        rw [hhidden]
        rfl
    obtain ⟨U, hUe, hUw, hUG⟩ := compose d p 1 n (m * M) P Z'
    let L := n + m * M
    let W : ReLUNet d L := ⟨U.p, U.inputWidth, U.outputWidth, U.positiveWidth, U.weight, U.bias⟩
    have hWL : 0 < L := by dsimp [L]; omega
    have hdepth : (L : ℝ) ≤ B * ((Q : ℝ) + ((M : ℝ) + 1)) := by
      have hn' : (n : ℝ) ≤ (2 * (d : ℝ) + 8) * (Q : ℝ) := by exact_mod_cast hnQ
      have hn'' := hn'.trans (mul_le_mul_of_nonneg_right hBd (by positivity : (0 : ℝ) ≤ Q))
      dsimp [L]
      push_cast
      calc
        _ ≤ B * (Q : ℝ) + B * ((M : ℝ) + 1) := add_le_add hn'' (by exact_mod_cast errdepth)
        _ = _ := by ring
    refine ⟨L, W.eval, hdepth, ⟨hWL, by linarith, W, ?_, ?_, rfl⟩, ?_⟩
    · intro k
      apply (Finset.le_sup (f := fun k : Fin (L + 2) => U.p k.val) (Finset.mem_univ k)).trans
      apply hUw.trans
      apply max_le hPwide
      exact Finset.sup_le (fun k _ => (hZW k).trans (max_le hpw hMW))
    · change W.ssnp ≤ _
      rw [(scalarize d L U).1]
      apply hUG.trans
      have hz : Z'.ssnp ≤ Pcost := (scalarize p (m * M) Z').1.symm.trans_le hZG
      have hnp : 0 ≤ P.ssnp := by
        unfold VectorReLUNet.ssnp
        apply Finset.prod_nonneg
        intro k _
        unfold VectorReLUNet.layerSSNP
        apply Real.sSup_nonneg
        rintro a ⟨I,J,_,_,rfl⟩
        unfold VectorReLUNet.submatrixNorm
        split_ifs <;> positivity
      exact (mul_le_mul hz hPcost hnp hPcost_nonneg).trans (by dsimp [Gamma]; linarith)
    · intro x
      let z := P.eval (fun i => (x i : ℝ))
      have hout (e : Trace) (i : Fin q) :
          z (out (tr e, i)) = (V e).eval (fun j => (X x j : ℝ)) i := by
        change P.eval _ (out (tr e, i)) = _
        rw [(hPe x).1, tr.symm_apply_apply]
      have hu0 (l : Lane) (i : Idx) : u z l i ∈ Set.Icc (0 : ℝ) 1 := by
        rcases i with _ | (j | j)
        · have hmem := (hVe l.1 (X x)).1 l.2.1 l.2.2
          dsimp only [u, slope, row, bias]
          rw [add_zero, one_div_mul_eq_div, hout]
          exact ⟨div_nonneg hmem.1 hE.le, (div_le_one hE).2 hmem.2⟩
        · have hmem := (hVe l.1 (X x)).2.1 j (l.2.1 j)
          dsimp only [u, slope, row, bias]
          rw [add_zero, one_div_mul_eq_div, hout]
          exact ⟨div_nonneg hmem.1 (hbg _).le, (div_le_one (hbg _)).2 hmem.2⟩
        · dsimp only [u, slope, row, bias, z]
          rw [(hPe x).2, rend]
          exact hrho _ _ (x j.val).2
      have htensor : (∑ l : Lane, wt l * ∏ i : Idx, u z l i) = F x := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro e _
        rw [Fintype.sum_prod_type]
        change _ = _ * (∑ a, b e a * ∏ j, T j (a j) (X x j : ℝ))
        rw [(hVe e (X x)).2.2, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro tau _
        rw [Fin.sum_univ_two]
        have hkeep (j : Fin d) : z (keep j) = (x j : ℝ) := (hPe x).2 j
        simp only [Idx, Fintype.prod_sum_type, wt, if_pos rfl, show (1 : Fin 2) ≠ 0 by decide,
          if_false, u, row, slope, bias, add_zero, one_div_mul_eq_div, hout, hkeep, rend, Fintype.prod_unique]
        field_simp [hE.ne']
        <;> ring
      have hfinal : W.eval (fun i => (x i : ℝ)) = Z.eval z := by
        rw [(scalarize d L U).2, hUe]
        exact ((scalarize p (m * M) Z').2 z).symm
      rw [hfinal, ← htensor]
      have hsum : (∑ j : Fin S, wt (lx.symm j) * ∏ i : Fin d, u z (lx.symm j) (ix.symm i)) =
          ∑ l : Lane, wt l * ∏ i : Idx, u z l i := by
        apply Fintype.sum_equiv lx.symm
        intro j
        congr 1
        exact Fintype.prod_equiv ix.symm _ _ (fun _ => rfl)
      have hbound := hZe z (fun j i => hu0 (lx.symm j) (ix.symm i))
      change |Z.eval z - (∑ j : Fin S, wt (lx.symm j) * ∏ i : Fin d, u z (lx.symm j) (ix.symm i))| ≤
        (S : ℝ) * E * (C * rate) at hbound
      rw [hsum] at hbound
      apply hbound.trans
      calc
        _ = ((S : ℝ) * C) * E * rate := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBC hE.le) hrate
  /- @proof-region region.target-node.session.00a29b746f1c45f0 end -/

end

end Statlib.Imported
