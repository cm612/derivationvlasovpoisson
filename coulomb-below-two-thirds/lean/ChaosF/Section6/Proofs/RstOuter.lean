module

public import ChaosF.Section6.Proofs.RstCommon
public import ChaosF.Section7.SignedDefs

/-! # Part F: the outer restart, from the path data, the signed sum and the comparison on the suffix

The two inputs `hpath` (the statement of `S7.path_data_outer`, with `S7.outerRe` written out) and `hsuf` (the statement of `S7.suffix_outer`) are hypotheses. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open ChaosF.S6 ChaosF.S7

/-- The pair integral does not depend on the orientation of the pair. -/
theorem rst_workAt_symm {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) {Bs : ℕ → ℝ} (hsm : IsSmoothed Bs (F.E.K N) (scRho N) F.Kt)
    (x y : ℝ → Pos) (hxy : ∀ t, y t = -x t) (J : Set ℝ) (i j : Fin N) : F.workAt s Z x J i j = F.workAt s Z y J j i := by
  have hc (t : ℝ) : F.coef s Z j i t = -F.coef s Z i j t := by
    unfold Pred.coef
    have hv : ‖(F.rel s Z j i F.α).2‖ = ‖(F.rel s Z i j F.α).2‖ := by
      simp only [Pred.rel, Prod.snd_sub]
      exact norm_sub_rev _ _
    rw [hv, ← smul_neg, neg_sub]
  unfold Pred.workAt
  congr 1
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun t => ?_
  change inner ℝ (fineK F.E F.Kt N (x t)) (F.coef s Z i j t) = inner ℝ (fineK F.E F.Kt N (y t)) (F.coef s Z j i t)
  rw [hxy, hc, cap_fine_odd hsm, inner_neg_left, inner_neg_right, neg_neg]

theorem rst_incr_symm (F : Pred) {N : ℕ} (L : Restart N) (χ : ℝ → ℝ) (Zh Z : Config N) {Bs : ℕ → ℝ}
    (hsm : IsSmoothed Bs (F.E.K N) (scRho N) F.Kt) (i j : Fin N) : incr F L χ Zh Z i j = incr F L χ Zh Z j i := by
  have hy (t : ℝ) : ypos F L false Z j i t = -ypos F L false Z i j t := by
    simp only [ypos, Pred.dz, Prod.fst_sub, neg_sub]
  have hQ (t : ℝ) : Qhat F L χ Zh Z j i t = -Qhat F L χ Zh Z i j t := by
    simp only [Qhat, dzQ, neg_sub]
  unfold incr
  rw [cap_mult_symm _ Z i j, cap_mark_symm _ Z L.Em i j,
    rst_workAt_symm _ Z hsm (fun t => ypos F L false Z i j t + Qhat F L χ Zh Z i j t)
      (fun t => ypos F L false Z j i t + Qhat F L χ Zh Z j i t) (fun t => by simp only [hy, hQ, neg_add]) _ i j,
    rst_workAt_symm _ Z hsm (ypos F L false Z i j) (ypos F L false Z j i) hy _ i j]

/-- The weighted work from `a` along the translated predictors is the term of `Π_a` plus the increment. -/
theorem rst_pairWork_hat (F : Pred) {N : ℕ} (L : Restart N) (χ : ℝ → ℝ) (Z : ℝ → Config N) (Zh : Config N) (i j : Fin N) :
    mu F L Z false i j * mk F L Z false i j * pairWork F L Z (Uhat F L χ Zh (Z L.I.a)) false i j =
      F.mult L.I.a (Z L.I.a) i j * F.mark L.I.a (Z L.I.a) L.Em i j * F.work L.I.a (Z L.I.a) (Icc L.I.b L.T') i j +
        incr F L χ Zh (Z L.I.a) i j := by
  have hf : L.I.from' false = L.I.a := rfl
  by_cases h0 : F.mult L.I.a (Z L.I.a) i j = 0
  · simp only [mu, incr, hf, h0, zero_mul, add_zero]
  have hy : yv F L Z (Uhat F L χ Zh (Z L.I.a)) false i j =
      fun t => ypos F L false (Z L.I.a) i j t + Qhat F L χ Zh (Z L.I.a) i j t := by
    funext t
    simp only [yv, hf, Bool.false_eq_true, false_or, h0, ite_false, Qhat]
  have hw : F.work L.I.a (Z L.I.a) (Icc L.I.b L.T') i j =
      F.workAt L.I.a (Z L.I.a) (ypos F L false (Z L.I.a) i j) (Icc L.I.b L.T') i j := rfl
  unfold mu mk pairWork incr
  rw [hy, hw, hf]
  ring

theorem rst_pairWork_back (F : Pred) {N : ℕ} (L : Restart N) (Z : ℝ → Config N) (U : Fin N → ℝ → Pos) (i j : Fin N) :
    mu F L Z true i j * mk F L Z true i j * pairWork F L Z U true i j =
      F.mult L.I.b (Z L.I.b) i j * F.mark L.I.b (Z L.I.b) L.Em i j * F.work L.I.b (Z L.I.b) (Icc L.I.b L.T') i j := by
  have hy : yv F L Z U true i j = fun t => (F.dz L.I.b (Z L.I.b) i j t).1 := by
    funext t
    have hf : L.I.from' true = L.I.b := rfl
    simp only [yv, ypos, hf, true_or, ite_true, add_zero]
  unfold mu mk pairWork Pred.work
  rw [hy]
  rfl

theorem rst_outer_restart (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf a₀ : ℝ) (ha₀ : 0 < a₀) (r : RunConst)
    (hpath : ∀ a₀ : ℝ, 0 < a₀ → ∀ A : ℝ, 20 ≤ A →
      ∃ mA : ℕ, ∀ mc ≥ mA, ∃ c₀ Cl : ℝ, 0 < c₀ ∧ ∃ ml m₁ : ℕ, ∀ κ ≥ (1 : ℝ), ∀ (Ct : ℝ) (mt : ℕ), ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ ∃ m₂ k N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ Kt KR : Pos → Pos, IsSmoothed Bs (E.K N) (scRho N) Kt → IsTrunc Bs (scRf N) KR → Tested (N := N) E a₀ k fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ jo < nSteps (outerLen T N) te, ∃ J : Finset (Fin N),
        let F : Pred := ⟨E, Kt, KR, P, startOf (avgLen E.T N) (jo / nAvg E.T N), endOf (avgLen E.T N) te (jo / nAvg E.T N)⟩
        let L : Restart N := ⟨outStep R E Z te J jo, endOf (avgLen E.T N) te (jo / nAvg E.T N), scTau N, hMark N, outMark P N (outStep R E Z te J jo).b⟩
        (∀ back, F.Setup (L.I.from' back) P Bs T pad Cf cf N) ∧ L.Outer ∧ ∃ (Zh : Config N) (ξ : Fin N → Pos), (∀ l, ‖ξ l‖ ≤ 1) ∧ Z L.I.a = shift Zh ξ ∧ let U := Uhat F L P.χ Zh (Z L.I.a)
          (∃ S₀ S : Finset (Fin N), PathData F L Z U P.χ κ c₀ c₁ (Cl * logScale N ^ ml) (Ct * logScale N ^ mt) (C₁ * logScale N ^ m₂) m₁ S₀ S) ∧
          ∃ S : Finset (Fin N), (Sᶜ.card : ℝ) ≤ C₁ * logScale N ^ m₂ * likelihoodScale N ∧ S ⊆ F.canon L.I.a (Z L.I.a) A mc ∧
            |∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), incr F L P.χ Zh (Z L.I.a) i j| ≤ tiny L c₁ ∧
            ∀ i ∈ S, ∑ j ∈ S.erase i, |incr F L P.χ Zh (Z L.I.a) i j| ≤ C₁ * logScale N ^ m₂ * sStar2 E N)
    (hsuf : AlongPath P Bs T pad Cf cf P.χ fun {N} F L Z U _ _ _ Λ₂ c _ S => L.Outer →
      ∀ (Zh : Config N) (ξ : Fin N → Pos), (∀ l, ‖ξ l‖ ≤ 1) → Z L.I.a = shift Zh ξ → U = Uhat F L P.χ Zh (Z L.I.a) →
        ∑ i ∈ S, ∑ j ∈ S.erase i, |mu F L Z false i j * mk F L Z false i j * pairWork F L Z U false i j - mu F L Z true i j * mk F L Z true i j * pairWork F L Z U true i j| ≤
          Λ₂ * (L.I.P * sStar2 F.E N) + tiny L c) :
    ∃ A₀ : ℝ, 20 ≤ A₀ ∧ ∀ A ≥ A₀, ∃ m₀ : ℕ, ∀ m₁ ≥ m₀, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ m mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ Kt KR : Pos → Pos, IsSmoothed Bs (E.K N) (scRho N) Kt → IsTrunc Bs (scRf N) KR →
        Tested (N := N) E a₀ mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ jo < nSteps (outerLen T N) te,
          let F : Pred := ⟨E, Kt, KR, P, startOf (avgLen T N) (jo / nAvg T N), endOf (avgLen T N) te (jo / nAvg T N)⟩
          let a := startOf (outerLen T N) jo
          let b₁ := endOf (outerLen T N) te jo
          |F.Pi a (Z a) (outMark P N b₁) (Icc b₁ F.θ) (F.canon a (Z a) A m₁) -
              F.Pi b₁ (Z b₁) (outMark P N b₁) (Icc b₁ F.θ) (F.canon b₁ (Z b₁) A m₁)| ≤
            C * logScale N ^ m * (R.outerP E Z te jo * sStar2 E N) + (N : ℝ) ^ (-c) * (likelihoodScale N * sch1 N) := by
  refine ⟨20, le_rfl, fun A hA => ?_⟩
  obtain ⟨mcan, hcan⟩ := rst_canon_tested P hP Bs T pad Cf cf A hA
  obtain ⟨mA, hpathA⟩ := hpath (a₀ + 1) (by linarith) A hA
  refine ⟨max mcan mA, fun m₁ hm₁ => ?_⟩
  obtain ⟨Cp, hCp, Np, hpc⟩ := pair_cap_proof P hP Bs T pad Cf cf A hA m₁
  obtain ⟨c₀, Cl, hc₀, ml, mp, hpath'⟩ := hpathA m₁ (le_trans (le_max_right _ _) hm₁)
  obtain ⟨K, c₂, hc₂, hs⟩ := hsuf c₀ Cl ml mp hc₀
  obtain ⟨κ₀, Ct, mt, hs'⟩ := hs K le_rfl c₂ ⟨hc₂, le_rfl⟩
  obtain ⟨c₁, C₁, hc₁, m₂, kp, N₁, ht⟩ := hpath' (max κ₀ 1) (le_max_right _ _) Ct mt
  obtain ⟨Cs, c, hCs, hc, ms, N₂, hsuffix⟩ := hs' (max κ₀ 1) (le_max_left _ _) Ct le_rfl mt le_rfl c₁ C₁ m₂ hc₁
  obtain ⟨Cc, hCc, mc, Nc, hcanon⟩ := hcan m₁ (le_trans (le_max_left _ _) hm₁) (a₀ + 1) (by linarith)
  set c' : ℝ := min c c₁ / 2 with hc'
  have hc'0 : 0 < c' := by have := lt_min hc hc₁; positivity
  obtain ⟨N₄, hN₄⟩ := Filter.eventually_atTop.mp
    (((tendsto_rpow_atTop hc'0).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 2)
  refine ⟨2 * Cp * (2 * |C₁| + Cc) + Cs + (2 * |C₁| + Cc) * |C₁|, c', by positivity, hc'0, 2 * (m₂ + mc + ms), max kp 16 + 1, ?_⟩
  by_cases hT : 0 < T
  swap
  · exact ⟨0, fun E hE hET => absurd (hET ▸ hE.data.T_pos) hT⟩
  obtain ⟨N₃, hpart⟩ := partition_lengths_proof T hT
  refine ⟨max (max (max N₁ N₂) (max Np Nc)) (max N₃ N₄), ?_⟩
  intro E hE hET N hN hN2 Kt KR hKt hKR
  have h1 := ht E hE hET N (by omega) hN2 Kt KR hKt hKR
  have h2 := hcanon E hE hET N (by omega) hN2
    (fun te jo => ⟨E, Kt, KR, P, startOf (avgLen T N) (jo / nAvg T N), endOf (avgLen T N) te (jo / nAvg T N)⟩)
    (fun te jo back => if back then endOf (outerLen T N) te jo else startOf (outerLen T N) jo) (fun _ _ => rfl)
  refine rst_tested_mono (tested_and_proof hN2 le_rfl h1 h2 (rst_p_one hN2)) ?_
  intro te hte Z _ hQ R hR jo hjo
  have hte0 : 0 ≤ te := by
    obtain ⟨l, rfl⟩ := hte
    exact le_min hE.data.T_pos.le (by positivity)
  have hjo' : jo < nSteps (innerLen T N) te := by
    have hp := hpart N (by omega)
    have hin : innerLen T N ∈ Icc (scH N / 2) (scH N) := hp.2.2.2.2.2.1
    have hH : 0 < scH N := powScale_pos _ (by omega)
    have hl0 : 0 < innerLen T N := lt_of_lt_of_le (by linarith) hin.1
    have hn : (1 : ℝ) ≤ nInner T N := by exact_mod_cast hp.2.1
    have hle : innerLen T N ≤ outerLen T N := by
      rw [hp.2.2.2.2.2.2.2.2]
      exact le_mul_of_one_le_left hl0.le hn
    exact hjo.trans_le (Nat.ceil_mono (div_le_div_of_nonneg_left hte0 hl0 hle))
  subst hET
  obtain ⟨J, hsetup, hOuter, Zh, ξ, hξ, hZ, hrest⟩ := hQ.1 R hR jo hjo
  obtain ⟨⟨S₀, S, hD⟩, S', hS'c, hS'a, hsigned, hrows⟩ := hrest
  set I := outStep R E Z te J jo with hI
  set F : Pred := ⟨E, Kt, KR, P, startOf (avgLen E.T N) (jo / nAvg E.T N), endOf (avgLen E.T N) te (jo / nAvg E.T N)⟩ with hF
  set L : Restart N := ⟨I, endOf (avgLen E.T N) te (jo / nAvg E.T N), scTau N, hMark N, outMark P N I.b⟩ with hL
  intro F' a b₁
  change |F.Pi I.a (Z I.a) (outMark P N I.b) (Icc I.b L.T') (F.canon I.a (Z I.a) A m₁) -
      F.Pi I.b (Z I.b) (outMark P N I.b) (Icc I.b L.T') (F.canon I.b (Z I.b) A m₁)| ≤
    (2 * Cp * (2 * |C₁| + Cc) + Cs + (2 * |C₁| + Cc) * |C₁|) * logScale N ^ (2 * (m₂ + mc + ms)) * (I.P * sStar2 E N) +
      (N : ℝ) ^ (-c') * (likelihoodScale N * sch1 N)
  have hab : I.a ≤ I.b := hD.ok.order
  have hbT : I.b ≤ L.T' := hD.ok.suffix
  have hTθ : L.T' ≤ F.θ := hD.ok.stop
  have hbte : I.b ≤ te := min_le_right _ _
  have hsa : F.Setup I.a P Bs E.T pad Cf cf N := hsetup false
  have hsb : F.Setup I.b P Bs E.T pad Cf cf N := hsetup true
  have hmiss_a : (((F.canon I.a (Z I.a) A m₁)ᶜ.card : ℝ)) ≤ Cc * logScale N ^ mc * likelihoodScale N :=
    hQ.2 jo hjo' false hsa (hab.trans hbte)
  have hmiss_b : (((F.canon I.b (Z I.b) A m₁)ᶜ.card : ℝ)) ≤ Cc * logScale N ^ mc * likelihoodScale N :=
    hQ.2 jo hjo' true hsb hbte
  have hsum := hsuffix F N L Z (Uhat F L P.χ Zh (Z L.I.a)) S₀ S (by omega) hsetup hD hOuter Zh ξ hξ hZ rfl
  have hEm : ∀ t, outMark P N I.b t ∈ Icc (0 : ℝ) 1 := fun t => hP.φm.2.1 _
  -- the exchange of the lists
  set Ca := F.canon I.a (Z I.a) A m₁ with hCa
  set Cb := F.canon I.b (Z I.b) A m₁ with hCb
  set W := S ∩ S' ∩ Ca ∩ Cb with hW
  have hWa : W ⊆ Ca := fun x hx => (Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).2
  have hWb : W ⊆ Cb := fun x hx => (Finset.mem_inter.mp hx).2
  have hWS : W ⊆ S := fun x hx => (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).1).1
  have hWS' : W ⊆ S' := fun x hx => (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).1).2
  have hex := rst_exchange hWa hWb (fun U => F.Pi I.a (Z I.a) (outMark P N I.b) (Icc I.b L.T') U)
    (fun U => F.Pi I.b (Z I.b) (outMark P N I.b) (Icc I.b L.T') U) Cp (sStar2 E N)
    (fun Q => (hpc F N I.a (by omega) hsa (Z I.a) _ hEm I.b L.T' hab hbT hTθ Q).2)
    (fun Q => (hpc F N I.b (by omega) hsb (Z I.b) _ hEm I.b L.T' le_rfl hbT hTθ Q).2)
  -- the common list
  have hmid : |F.Pi I.a (Z I.a) (outMark P N I.b) (Icc I.b L.T') W - F.Pi I.b (Z I.b) (outMark P N I.b) (Icc I.b L.T') W| ≤
      (Cs * logScale N ^ ms * (I.P * sStar2 E N) + (N : ℝ) ^ (-c) * (likelihoodScale N * sch1 N)) +
        ((N : ℝ) ^ (-c₁) * (likelihoodScale N * sch1 N) + ((S' \ W).card : ℝ) * (C₁ * logScale N ^ m₂ * sStar2 E N)) := by
    let g := fun i k => mu F L Z false i k * mk F L Z false i k * pairWork F L Z (Uhat F L P.χ Zh (Z L.I.a)) false i k -
      mu F L Z true i k * mk F L Z true i k * pairWork F L Z (Uhat F L P.χ Zh (Z L.I.a)) true i k
    have hsplit : F.Pi I.a (Z I.a) (outMark P N I.b) (Icc I.b L.T') W - F.Pi I.b (Z I.b) (outMark P N I.b) (Icc I.b L.T') W =
        (∑ i ∈ W, ∑ k ∈ W.filter (fun k => i < k), g i k) -
          ∑ i ∈ W, ∑ k ∈ W.filter (fun k => i < k), incr F L P.χ Zh (Z L.I.a) i k := by
      unfold Pred.Pi
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [g]
      rw [rst_pairWork_hat F L P.χ Z Zh i k, rst_pairWork_back]
      change F.mult I.a (Z I.a) i k * F.mark I.a (Z I.a) L.Em i k * F.work I.a (Z I.a) (Icc I.b L.T') i k -
          F.mult I.b (Z I.b) i k * F.mark I.b (Z I.b) L.Em i k * F.work I.b (Z I.b) (Icc I.b L.T') i k =
        F.mult I.a (Z I.a) i k * F.mark I.a (Z I.a) L.Em i k * F.work I.a (Z I.a) (Icc I.b L.T') i k + incr F L P.χ Zh (Z I.a) i k -
          F.mult I.b (Z I.b) i k * F.mark I.b (Z I.b) L.Em i k * F.work I.b (Z I.b) (Icc I.b L.T') i k - incr F L P.χ Zh (Z I.a) i k
      ring
    rw [hsplit]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · refine (rst_lt_sum_abs hWS g).trans (hsum.trans (le_of_eq ?_))
      unfold tiny
      rw [hOuter.1]
    · have hsm : IsSmoothed Bs (F.E.K N) (scRho N) F.Kt := hsa.ok.smoothed
      refine (rst_signed_delete hWS' (incr F L P.χ Zh (Z L.I.a)) (rst_incr_symm F L P.χ Zh (Z L.I.a) hsm) _ hrows).trans
        (add_le_add (hsigned.trans (le_of_eq ?_)) le_rfl)
      unfold tiny
      rw [hOuter.1]
  -- counting
  have hp1 := rst_p_one hN2
  have hL1 := rst_logScale_one hN2
  have hpP : likelihoodScale N ≤ I.P := hD.ok.allow.1
  have hPnn : 0 ≤ I.P := le_trans (by linarith) hpP
  have hs2 := rst_sStar2_nonneg E N
  have hmS : (Sᶜ.card : ℝ) ≤ C₁ * logScale N ^ m₂ * I.P := hD.missing
  set M := logScale N ^ (m₂ + mc + ms) with hM
  have hM1 : 1 ≤ M := one_le_pow₀ hL1
  have hMM : logScale N ^ (2 * (m₂ + mc + ms)) = M * M := by rw [hM, two_mul, pow_add]
  have hM2 : logScale N ^ m₂ ≤ M := pow_le_pow_right₀ hL1 (by omega)
  have hMc : logScale N ^ mc ≤ M := pow_le_pow_right₀ hL1 (by omega)
  have hMs : logScale N ^ ms ≤ M := pow_le_pow_right₀ hL1 (by omega)
  have hC1 : C₁ * logScale N ^ m₂ ≤ |C₁| * M := mul_le_mul (le_abs_self _) hM2 (by positivity) (abs_nonneg _)
  have hS : (Sᶜ.card : ℝ) ≤ |C₁| * M * I.P := hmS.trans (mul_le_mul_of_nonneg_right hC1 hPnn)
  have hS' : (S'ᶜ.card : ℝ) ≤ |C₁| * M * I.P := hS'c.trans (mul_le_mul hC1 hpP (by linarith) (by positivity))
  have hSS : (((S ∩ S')ᶜ).card : ℝ) ≤ |C₁| * M * I.P + |C₁| * M * I.P := by
    rw [Finset.compl_inter]
    have : (((Sᶜ ∪ S'ᶜ).card : ℝ)) ≤ (Sᶜ.card : ℝ) + (S'ᶜ.card : ℝ) := by exact_mod_cast Finset.card_union_le _ _
    linarith
  have hcount (x : ℝ) (hx : x ≤ Cc * logScale N ^ mc * likelihoodScale N) : x ≤ Cc * M * I.P :=
    hx.trans (mul_le_mul (mul_le_mul_of_nonneg_left hMc hCc.le) hpP (by linarith) (by positivity))
  have hcard := rst_card_sdiff (S ∩ S') Ca Cb W hW.symm
  set D := (2 * |C₁| + Cc) * M * I.P with hD'
  have hca : ((Ca \ W).card : ℝ) ≤ D := by
    have := hcard.1.trans (add_le_add hSS (hcount _ hmiss_b))
    refine this.trans (le_of_eq ?_)
    rw [hD']; ring
  have hcb : ((Cb \ W).card : ℝ) ≤ D := by
    have := hcard.2.trans (add_le_add hSS (hcount _ hmiss_a))
    refine this.trans (le_of_eq ?_)
    rw [hD']; ring
  have hS'W : ((S' \ W).card : ℝ) ≤ D :=
    le_trans (by exact_mod_cast Finset.card_le_card (Finset.sdiff_subset_sdiff hS'a subset_rfl)) hca
  have hDnn : 0 ≤ D := le_trans (Nat.cast_nonneg _) hca
  have hta := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hca hCp.le) hs2
  have htb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcb hCp.le) hs2
  have htr : ((S' \ W).card : ℝ) * (C₁ * logScale N ^ m₂ * sStar2 E N) ≤ D * (|C₁| * M * sStar2 E N) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC1 hs2) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hS'W (by positivity))
  have hts : Cs * logScale N ^ ms * (I.P * sStar2 E N) ≤ Cs * M * (I.P * sStar2 E N) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMs hCs.le) (mul_nonneg hPnn hs2)
  -- the small terms
  have htiny : (N : ℝ) ^ (-c) * (likelihoodScale N * sch1 N) + (N : ℝ) ^ (-c₁) * (likelihoodScale N * sch1 N) ≤
      (N : ℝ) ^ (-c') * (likelihoodScale N * sch1 N) := by
    have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have hn0 : (0 : ℝ) < N := by linarith
    have h2c : 2 ≤ (N : ℝ) ^ c' := hN₄ N (by omega)
    have hhalf : (N : ℝ) ^ (-(2 * c')) ≤ (N : ℝ) ^ (-c') / 2 := by
      have e : (N : ℝ) ^ (-(2 * c')) = (N : ℝ) ^ (-c') * ((N : ℝ) ^ c')⁻¹ := by
        rw [← Real.rpow_neg hn0.le, ← Real.rpow_add hn0]; congr 1; ring
      rw [e, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) h2c) (by positivity)
    have hle (x : ℝ) (hx : 2 * c' ≤ x) : (N : ℝ) ^ (-x) ≤ (N : ℝ) ^ (-c') / 2 :=
      (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)).trans hhalf
    have hx : 0 ≤ likelihoodScale N * sch1 N := mul_nonneg (by linarith) (powScale_pos _ (by omega)).le
    have e2 : 2 * c' = min c c₁ := by rw [hc']; ring
    have := add_le_add (hle c (e2 ▸ min_le_left _ _)) (hle c₁ (e2 ▸ min_le_right _ _))
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (this.trans (le_of_eq (by ring))) hx
  refine hex.trans ?_
  have hfin := add_le_add (add_le_add hta htb)
    (hmid.trans (add_le_add (add_le_add hts le_rfl) (add_le_add le_rfl htr)))
  refine hfin.trans ?_
  rw [hMM]
  have hMle : M ≤ M * M := le_mul_of_one_le_left (by linarith) hM1
  have hbase : 0 ≤ I.P * sStar2 E N := mul_nonneg hPnn hs2
  have hlin : (2 * Cp * (2 * |C₁| + Cc) + Cs) * (M * (I.P * sStar2 E N)) ≤
      (2 * Cp * (2 * |C₁| + Cc) + Cs) * (M * M * (I.P * sStar2 E N)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hMle hbase) (by positivity)
  rw [hD']
  linear_combination hlin + htiny

end ChaosF.Proofs
