module

public import ChaosF.Section6.Proofs.RstCommon

/-! # Part F: the inner restart, from the path data and the comparison on the suffix

The two inputs `hpath` (the statement of `S7.path_data_inner`, with `S7.innerRe` written out) and `hsuf` (the statement of `S7.suffix_inner`) are hypotheses. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open ChaosF.S6 ChaosF.S7

/-- Without variation the works on the suffix are the works of the two predictors. -/
theorem rst_pairWork_zero (F : Pred) {N : ℕ} (L : Restart N) (Z : ℝ → Config N) (U : Fin N → ℝ → Pos) (hU : ∀ i t, U i t = 0)
    (back : Bool) (i j : Fin N) :
    pairWork F L Z U back i j = F.work (L.I.from' back) (Z (L.I.from' back)) (Icc L.I.b L.T') i j := by
  have hU' : U = fun _ _ => 0 := funext fun i => funext fun t => hU i t
  have hy : yv F L Z U back i j = fun t => (F.dz (L.I.from' back) (Z (L.I.from' back)) i j t).1 := by
    funext t
    subst hU'
    simp [yv, ypos, dzQ, shiftQ]
  unfold pairWork Pred.work
  rw [hy]

theorem rst_inner_restart (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf a₀ : ℝ) (ha₀ : 0 < a₀) (r : RunConst)
    (hpath : ∀ a₀ : ℝ, 0 < a₀ → ∃ c₀ Cl : ℝ, 0 < c₀ ∧ ∃ ml m₁ : ℕ, ∀ κ ≥ (1 : ℝ), ∀ (Ct : ℝ) (mt : ℕ), ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ ∃ m₂ k N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ Kt KR : Pos → Pos, IsSmoothed Bs (E.K N) (scRho N) Kt → IsTrunc Bs (scRf N) KR → Tested (N := N) E a₀ k fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ j < nSteps (innerLen T N) te,
        let F : Pred := ⟨E, Kt, KR, P, startOf (avgLen E.T N) (j / nInner E.T N / nAvg E.T N), endOf (avgLen E.T N) te (j / nInner E.T N / nAvg E.T N)⟩
        let L : Restart N := ⟨R.inner E Z te j, endOf (outerLen E.T N) te (j / nInner E.T N), sch1 N, scH N, inMark (R.inner E Z te j).a (R.inner E Z te j).b⟩
        (∀ back, F.Setup (L.I.from' back) P Bs T pad Cf cf N) ∧ L.InnerL ∧
          ∃ S₀ S : Finset (Fin N), PathData F L Z (fun _ _ => 0) P.χ κ c₀ c₁ (Cl * logScale N ^ ml) (Ct * logScale N ^ mt) (C₁ * logScale N ^ m₂) m₁ S₀ S)
    (hsuf : AlongPath P Bs T pad Cf cf P.χ fun {N} F L Z U _ _ _ Λ₂ c _ S => L.InnerL → (∀ i t, U i t = 0) →
      ∑ i ∈ S, ∑ j ∈ S.erase i, |mu F L Z false i j * mk F L Z false i j * pairWork F L Z U false i j - mu F L Z true i j * mk F L Z true i j * pairWork F L Z U true i j| ≤
        Λ₂ * (L.I.P * sStar2 F.E N) + tiny L c) :
    ∃ A₀ : ℝ, 20 ≤ A₀ ∧ ∀ A ≥ A₀, ∃ m₀ : ℕ, ∀ m₁ ≥ m₀, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ m mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ Kt KR : Pos → Pos, IsSmoothed Bs (E.K N) (scRho N) Kt → IsTrunc Bs (scRf N) KR →
        Tested (N := N) E a₀ mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ j < nSteps (innerLen T N) te,
          let I := R.inner E Z te j
          let F : Pred := ⟨E, Kt, KR, P, startOf (avgLen T N) (j / nInner T N / nAvg T N), endOf (avgLen T N) te (j / nInner T N / nAvg T N)⟩
          let T' := endOf (outerLen T N) te (j / nInner T N)
          |F.Pi I.a (Z I.a) (inMark I.a I.b) (Icc I.b T') (F.canon I.a (Z I.a) A m₁) -
              F.Pi I.b (Z I.b) (inMark I.a I.b) (Icc I.b T') (F.canon I.b (Z I.b) A m₁)| ≤
            C * logScale N ^ m * (I.P * sStar2 E N) + (N : ℝ) ^ (-c) * (likelihoodScale N * scH N) := by
  refine ⟨20, le_rfl, fun A hA => ?_⟩
  obtain ⟨m₀, hcan⟩ := rst_canon_tested P hP Bs T pad Cf cf A hA
  refine ⟨m₀, fun m₁ hm₁ => ?_⟩
  obtain ⟨Cp, hCp, Np, hpc⟩ := pair_cap_proof P hP Bs T pad Cf cf A hA m₁
  obtain ⟨c₀, Cl, hc₀, ml, mp, hpath'⟩ := hpath (a₀ + 1) (by linarith)
  obtain ⟨K, c₂, hc₂, hs⟩ := hsuf c₀ Cl ml mp hc₀
  obtain ⟨κ₀, Ct, mt, hs'⟩ := hs K le_rfl c₂ ⟨hc₂, le_rfl⟩
  obtain ⟨c₁, C₁, hc₁, m₂, kp, N₁, ht⟩ := hpath' (max κ₀ 1) (le_max_right _ _) Ct mt
  obtain ⟨Cs, c, hCs, hc, ms, N₂, hsuffix⟩ := hs' (max κ₀ 1) (le_max_left _ _) Ct le_rfl mt le_rfl c₁ C₁ m₂ hc₁
  obtain ⟨Cc, hCc, mc, Nc, hcanon⟩ := hcan m₁ hm₁ (a₀ + 1) (by linarith)
  refine ⟨2 * Cp * (|C₁| + Cc) + Cs, c, by positivity, hc, m₂ + mc + ms, max kp 16 + 1,
    max (max N₁ N₂) (max Np Nc), ?_⟩
  intro E hE hET N hN hN2 Kt KR hKt hKR
  have h1 := ht E hE hET N (by omega) hN2 Kt KR hKt hKR
  have h2 := hcanon E hE hET N (by omega) hN2
    (fun te j => ⟨E, Kt, KR, P, startOf (avgLen T N) (j / nInner T N / nAvg T N), endOf (avgLen T N) te (j / nInner T N / nAvg T N)⟩)
    (fun te j back => if back then endOf (innerLen T N) te j else startOf (innerLen T N) j) (fun _ _ => rfl)
  refine rst_tested_mono (tested_and_proof hN2 le_rfl h1 h2 (rst_p_one hN2)) ?_
  intro te hte Z _ hQ R hR j hj
  subst hET
  obtain ⟨hsetup, hInner, S₀, S, hD⟩ := hQ.1 R hR j hj
  set I := R.inner E Z te j with hI
  set F : Pred := ⟨E, Kt, KR, P, startOf (avgLen E.T N) (j / nInner E.T N / nAvg E.T N), endOf (avgLen E.T N) te (j / nInner E.T N / nAvg E.T N)⟩ with hF
  set L : Restart N := ⟨I, endOf (outerLen E.T N) te (j / nInner E.T N), sch1 N, scH N, inMark I.a I.b⟩ with hL
  intro I' F' T'
  change |F.Pi I.a (Z I.a) (inMark I.a I.b) (Icc I.b L.T') (F.canon I.a (Z I.a) A m₁) -
      F.Pi I.b (Z I.b) (inMark I.a I.b) (Icc I.b L.T') (F.canon I.b (Z I.b) A m₁)| ≤
    (2 * Cp * (|C₁| + Cc) + Cs) * logScale N ^ (m₂ + mc + ms) * (I.P * sStar2 E N) + (N : ℝ) ^ (-c) * (likelihoodScale N * scH N)
  have hab : I.a ≤ I.b := hD.ok.order
  have hbT : I.b ≤ L.T' := hD.ok.suffix
  have hTθ : L.T' ≤ F.θ := hD.ok.stop
  have hbte : I.b ≤ te := min_le_right _ _
  have hsa : F.Setup I.a P Bs E.T pad Cf cf N := hsetup false
  have hsb : F.Setup I.b P Bs E.T pad Cf cf N := hsetup true
  have hmiss_a : (((F.canon I.a (Z I.a) A m₁)ᶜ.card : ℝ)) ≤ Cc * logScale N ^ mc * likelihoodScale N :=
    hQ.2 j hj false hsa (hab.trans hbte)
  have hmiss_b : (((F.canon I.b (Z I.b) A m₁)ᶜ.card : ℝ)) ≤ Cc * logScale N ^ mc * likelihoodScale N :=
    hQ.2 j hj true hsb hbte
  have hsum := hsuffix F N L Z (fun _ _ => 0) S₀ S (by omega) hsetup hD hInner (fun _ _ => rfl)
  have hEm : ∀ t, inMark I.a I.b t ∈ Icc (0 : ℝ) 1 := fun t => by
    unfold inMark; split <;> constructor <;> norm_num
  -- the exchange of the lists
  set Ca := F.canon I.a (Z I.a) A m₁ with hCa
  set Cb := F.canon I.b (Z I.b) A m₁ with hCb
  set W := S ∩ Ca ∩ Cb with hW
  have hWa : W ⊆ Ca := fun x hx => (Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).2
  have hWb : W ⊆ Cb := fun x hx => (Finset.mem_inter.mp hx).2
  have hWS : W ⊆ S := fun x hx => (Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).1
  have hex := rst_exchange hWa hWb (fun U => F.Pi I.a (Z I.a) (inMark I.a I.b) (Icc I.b L.T') U)
    (fun U => F.Pi I.b (Z I.b) (inMark I.a I.b) (Icc I.b L.T') U) Cp (sStar2 E N)
    (fun Q => (hpc F N I.a (by omega) hsa (Z I.a) _ hEm I.b L.T' hab hbT hTθ Q).2)
    (fun Q => (hpc F N I.b (by omega) hsb (Z I.b) _ hEm I.b L.T' le_rfl hbT hTθ Q).2)
  -- the common list
  have hmid : |F.Pi I.a (Z I.a) (inMark I.a I.b) (Icc I.b L.T') W - F.Pi I.b (Z I.b) (inMark I.a I.b) (Icc I.b L.T') W| ≤
      Cs * logScale N ^ ms * (I.P * sStar2 E N) + (N : ℝ) ^ (-c) * (likelihoodScale N * scH N) := by
    unfold Pred.Pi
    rw [← Finset.sum_sub_distrib]
    simp only [← Finset.sum_sub_distrib]
    refine (rst_lt_sum_abs hWS _).trans (le_trans (le_of_eq ?_) (hsum.trans (le_of_eq ?_)))
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      rw [rst_pairWork_zero F L Z _ (fun _ _ => rfl), rst_pairWork_zero F L Z _ (fun _ _ => rfl)]
      rfl
    · unfold tiny
      rw [hInner.1]
  -- counting
  have hp1 := rst_p_one hN2
  have hL1 := rst_logScale_one hN2
  have hpP : likelihoodScale N ≤ I.P := hD.ok.allow.1
  have hPnn : 0 ≤ I.P := le_trans (by linarith) hpP
  have hs2 := rst_sStar2_nonneg E N
  have hmS : (Sᶜ.card : ℝ) ≤ C₁ * logScale N ^ m₂ * I.P := hD.missing
  set M := logScale N ^ (m₂ + mc + ms) with hM
  have hM2 : logScale N ^ m₂ ≤ M := pow_le_pow_right₀ hL1 (by omega)
  have hMc : logScale N ^ mc ≤ M := pow_le_pow_right₀ hL1 (by omega)
  have hMs : logScale N ^ ms ≤ M := pow_le_pow_right₀ hL1 (by omega)
  have hS : (Sᶜ.card : ℝ) ≤ |C₁| * M * I.P := by
    refine hmS.trans (mul_le_mul_of_nonneg_right ?_ hPnn)
    exact mul_le_mul (le_abs_self _) hM2 (by positivity) (abs_nonneg _)
  have hcount (x : ℝ) (hx : x ≤ Cc * logScale N ^ mc * likelihoodScale N) : x ≤ Cc * M * I.P :=
    hx.trans (mul_le_mul (mul_le_mul_of_nonneg_left hMc hCc.le) hpP (by linarith) (by positivity))
  have hcard := rst_card_sdiff S Ca Cb W hW.symm
  have hca : ((Ca \ W).card : ℝ) ≤ (|C₁| + Cc) * M * I.P := by
    have := hcard.1.trans (add_le_add hS (hcount _ hmiss_b))
    linarith
  have hcb : ((Cb \ W).card : ℝ) ≤ (|C₁| + Cc) * M * I.P := by
    have := hcard.2.trans (add_le_add hS (hcount _ hmiss_a))
    linarith
  have hta := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hca hCp.le) hs2
  have htb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcb hCp.le) hs2
  have hts : Cs * logScale N ^ ms * (I.P * sStar2 E N) ≤ Cs * M * (I.P * sStar2 E N) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMs hCs.le) (mul_nonneg hPnn hs2)
  refine hex.trans ?_
  have := add_le_add (add_le_add hta htb) (hmid.trans (add_le_add hts le_rfl))
  refine this.trans (le_of_eq ?_)
  ring

end ChaosF.Proofs
