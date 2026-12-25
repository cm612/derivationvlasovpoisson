module
public import ChaosF.Section4.Proofs.TrpCtrV
public import ChaosF.Section4.Proofs.TrpPassN
public import ChaosF.Section4.Proofs.TrpPassB
public import ChaosF.Section4.Proofs.TrpBoundsK1
public import ChaosF.Section4.Proofs.TrpAsm
public import ChaosF.Section4.Proofs.PriceExteriorUniformFinal

/-! # `triple_sum_test`, the centred part: elementary ingredients of `trp_centred_stmt` (helper prefix `ctr_`) -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical Filter Topology
open scoped ENNReal

/-- The time mass of a step is at most `h`. -/
theorem ctr_nu {N : ℕ} {T : ℝ} (I : Step N) (ht : I.InTime T) : (trpNu I).real Set.univ ≤ I.h := by
  unfold trpNu
  rw [Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.2 ht.order)]
  exact ht.length

/-- (q) The factor `|q| ε^{-δ}` is at most one. -/
theorem ctr_qeps {N : ℕ} {E : Env} (hβ : BetaRange E.β) (hN : 2 ≤ N) :
    |charge N| * (E.ε N) ^ (-(1 / 10000 : ℝ)) ≤ 1 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN0 : (0 : ℝ) < N := by linarith
  have h1 : |charge N| = (N : ℝ) ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, abs_of_nonneg (by unfold charge; positivity)]
    rfl
  have h2 : (E.ε N) ^ (-(1 / 10000 : ℝ)) = (N : ℝ) ^ (E.β / 10000) := by
    show ((N : ℝ) ^ (-E.β)) ^ (-(1 / 10000 : ℝ)) = _
    rw [← Real.rpow_mul hN0.le]
    congr 1
    ring
  rw [h1, h2, ← Real.rpow_add hN0]
  apply Real.rpow_le_one_of_one_le_of_nonpos hN1
  linarith [hβ.2]

/-- (z) The numerical tail: the four bounds of the centred part against `N^{-η₁/2}`. -/
theorem ctr_z (η₁ : ℝ) (hη₁ : 0 < η₁) (hη₁1 : η₁ ≤ 1) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ h : ℝ, 0 ≤ h →
      8 * (h * (N : ℝ) ^ (100315 * eta - η₁) + 2 * Real.exp (-likelihoodScale N) * (h * (N : ℝ) ^ 40))
        ≤ (N : ℝ) ^ (-(η₁ / 2)) * (likelihoodScale N * h) := by
  have hθ : (0 : ℝ) < 100315 * eta := by norm_num [eta]
  have hT1 : Tendsto (fun N : ℕ => (N : ℝ) ^ (η₁ / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  have hT2 : Tendsto (fun N : ℕ => (N : ℝ) ^ (100315 * eta)) atTop atTop :=
    (tendsto_rpow_atTop hθ).comp tendsto_natCast_atTop_atTop
  have hT3 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (41 / (100315 * eta)) 1 one_pos).comp hT2
  have hT4 : Tendsto (fun N : ℕ => (N : ℝ) ^ (41 : ℝ) * Real.exp (-(N : ℝ) ^ (100315 * eta))) atTop
      (𝓝 0) := by
    have heta : eta ≠ 0 := by norm_num [eta]
    have hexp : (100315 * eta) * (41 / (100315 * eta)) = (41 : ℝ) := by
      field_simp
    refine hT3.congr fun N => ?_
    simp only [Function.comp_apply, neg_one_mul]
    rw [← Real.rpow_mul (by positivity), hexp]
  have hev4 : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (41 : ℝ) * Real.exp (-(N : ℝ) ^ (100315 * eta)) < 1 / 32 :=
    hT4.eventually (gt_mem_nhds (by norm_num))
  have hev1 : ∀ᶠ N : ℕ in atTop, (16 : ℝ) ≤ (N : ℝ) ^ (η₁ / 2) := hT1.eventually_ge_atTop 16
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 ((hev4.and hev1).and (Filter.eventually_ge_atTop 1))
  refine ⟨N₀, fun N hN h hh => ?_⟩
  obtain ⟨⟨h4, h16⟩, h1N⟩ := hN₀ N hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast h1N
  have hN0 : (0 : ℝ) < N := by linarith
  have hL : likelihoodScale N = (N : ℝ) ^ (100315 * eta) := trp_LS_eq N
  rw [hL]
  set θ := 100315 * eta with hθdef
  set e := Real.exp (-(N : ℝ) ^ θ) with hedef
  set P := (N : ℝ) ^ (θ - η₁) with hP
  set Q := (N : ℝ) ^ (η₁ / 2) with hQ
  set R := (N : ℝ) ^ (θ - η₁ / 2) with hR
  have hP0 : 0 < P := Real.rpow_pos_of_pos hN0 _
  have hRPQ : R = P * Q := by
    rw [hR, hP, hQ, ← Real.rpow_add hN0]
    congr 1
    ring
  have hNR : (N : ℝ) ^ (-(η₁ / 2)) * (N : ℝ) ^ θ = R := by
    rw [hR, ← Real.rpow_add hN0]
    congr 1
    ring
  -- bound on the second term: `32 e N^40 ≤ R`
  have hNinv : (N : ℝ) ^ (-1 : ℝ) ≤ R :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hE0 : 0 ≤ e := (Real.exp_pos _).le
  have hM : (N : ℝ) ^ (40 : ℕ) = (N : ℝ) ^ (40 : ℝ) := by
    rw [show (40 : ℝ) = ((40 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hsec : 32 * e * (N : ℝ) ^ (40 : ℕ) ≤ R := by
    rw [hM]
    have hfac : 32 * e * (N : ℝ) ^ (41 : ℝ) ≤ 1 := by
      have : (N : ℝ) ^ (41 : ℝ) * e < 1 / 32 := by
        rw [hedef]
        have hc : Real.exp (-(N : ℝ) ^ θ) = Real.exp (-(N : ℝ) ^ θ) := rfl
        rw [hc]; linarith [h4]
      nlinarith
    have hpow : (N : ℝ) ^ (-1 : ℝ) * (N : ℝ) ^ (41 : ℝ) = (N : ℝ) ^ (40 : ℝ) := by
      rw [← Real.rpow_add hN0]; norm_num
    calc 32 * e * (N : ℝ) ^ (40 : ℝ)
        = 32 * e * (N : ℝ) ^ (41 : ℝ) * (N : ℝ) ^ (-1 : ℝ) := by rw [← hpow]; ring
      _ ≤ 1 * (N : ℝ) ^ (-1 : ℝ) := by
          apply mul_le_mul_of_nonneg_right hfac
          exact Real.rpow_nonneg hN0.le _
      _ ≤ R := by linarith
  have hfirst : 8 * P ≤ P * Q / 2 := by nlinarith
  have hPQ : P * Q = R := hRPQ.symm
  have htot : 8 * P + 16 * e * (N : ℝ) ^ (40 : ℕ) ≤ R := by nlinarith
  have hLHS : 8 * (h * P + 2 * e * (h * (N : ℝ) ^ (40 : ℕ)))
      = h * (8 * P + 16 * e * (N : ℝ) ^ (40 : ℕ)) := by ring
  have hRHS : (N : ℝ) ^ (-(η₁ / 2)) * ((N : ℝ) ^ θ * h) = h * R := by
    rw [← hNR]; ring
  rw [hRHS, hLHS]
  exact mul_le_mul_of_nonneg_left htot hh

/-- (c) The exponential bound for the union over the lists of size `≤ ⌊x p⌋₊`, `x = |C'| L^{m'}`. -/
theorem ctr_c (a η₁ : ℝ) (ha : 0 ≤ a) (hη₁ : 0 < η₁) (hη₁1 : η₁ ≤ 1) (C' : ℝ) (m' : ℕ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ((2 * ((N : ℝ) + 1)) ^ ⌊|C'| * logScale N ^ m' * likelihoodScale N⌋₊ *
        Real.exp (-(a + 2) * (N : ℝ) ^ (100315 * eta + η₁))) / Real.exp (-likelihoodScale N)
        ≤ Real.exp (-(a + 1) * likelihoodScale N) / 2 := by
  obtain ⟨N₀, hN₀⟩ := trp_L_pow m' (η₁ / 4) (by positivity) (by linarith) |C'|
  obtain ⟨N₁, hN₁⟩ := ctr_exp_bound a η₁ hη₁ ha
  refine ⟨max N₀ N₁, fun N hN hN2 => ?_⟩
  have hK := hN₀ N (le_of_max_le_left hN) hN2
  have hK' : |C'| * logScale N ^ m' ≤ (N : ℝ) ^ (η₁ / 2) := by
    have e : (2 : ℝ) * (η₁ / 4) = η₁ / 2 := by ring
    rw [e] at hK
    exact hK
  have hL1 : (1 : ℝ) ≤ logScale N := (trp_logScale_bounds hN2).1
  have hp0 : 0 ≤ likelihoodScale N := by
    rw [trp_LS_eq]; exact Real.rpow_nonneg (by positivity) _
  have hx0 : 0 ≤ |C'| * logScale N ^ m' := by
    have : (0 : ℝ) ≤ logScale N ^ m' := pow_nonneg (by linarith) _
    exact mul_nonneg (abs_nonneg _) this
  have hd : ((⌊|C'| * logScale N ^ m' * likelihoodScale N⌋₊ : ℕ) : ℝ) ≤
      |C'| * logScale N ^ m' * likelihoodScale N :=
    Nat.floor_le (mul_nonneg hx0 hp0)
  exact hN₁ N (le_of_max_le_right hN) (|C'| * logScale N ^ m') _ hx0 hK' hd

/-- (d0) The mean kernel bound `D₁` of the variance. -/
theorem ctr_d0 {N : ℕ} {E : Env} {χ : ℝ → ℝ} {K : Pos → Pos} {back : Bool} {g : Phase → Phase → ℝ}
    {I : Step N} (Cm L : ℝ) (hCm : 0 ≤ Cm) (hCmL : Cm ≤ L) (hh : 0 ≤ I.h)
    (hq : 0 ≤ |charge N| * (E.ε N) ^ (-(1 / 10000 : ℝ)))
    (hmean : ∀ t z, ∫ w, ‖trpM I E χ K back g t z w‖ ∂(RepulsiveChaos.markLaw E.f (I.from' back)) ≤
      Cm * |charge N| * (E.ε N) ^ (-(1 / 10000 : ℝ)))
    (hν : (trpNu I).real Set.univ ≤ I.h) :
    ∀ z, I.h * ∫ t, (∫ w, ‖trpM I E χ K back g t z w‖ ∂(RepulsiveChaos.markLaw E.f (I.from' back)))
      ∂(trpNu I) ≤ L * |charge N| * I.h ^ 2 * (E.ε N) ^ (-(1 / 10000 : ℝ)) := by
  intro z
  set Q := |charge N| * (E.ε N) ^ (-(1 / 10000 : ℝ)) with hQ
  have hc : 0 ≤ Cm * Q := mul_nonneg hCm hq
  have hint : ∫ t, (∫ w, ‖trpM I E χ K back g t z w‖ ∂(RepulsiveChaos.markLaw E.f (I.from' back)))
      ∂(trpNu I) ≤ ∫ _t, (Cm * Q) ∂(trpNu I) :=
    integral_mono_of_nonneg (Eventually.of_forall fun t => integral_nonneg fun w => norm_nonneg _)
      (integrable_const _) (Eventually.of_forall fun t => by
        have := hmean t z
        rw [hQ]; calc _ ≤ _ := this
          _ = Cm * (|charge N| * (E.ε N) ^ (-(1 / 10000 : ℝ))) := by ring)
  rw [integral_const, smul_eq_mul] at hint
  have key : Cm * Q ≤ L * Q := mul_le_mul_of_nonneg_right hCmL hq
  calc I.h * ∫ t, (∫ w, ‖trpM I E χ K back g t z w‖ ∂(RepulsiveChaos.markLaw E.f (I.from' back)))
        ∂(trpNu I)
      ≤ I.h * ((trpNu I).real Set.univ * (Cm * Q)) := mul_le_mul_of_nonneg_left hint hh
    _ ≤ I.h * (I.h * (Cm * Q)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hν hc) hh
    _ ≤ I.h * (I.h * (L * Q)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left key hh) hh
    _ = L * |charge N| * I.h ^ 2 * (E.ε N) ^ (-(1 / 10000 : ℝ)) := by rw [hQ]; ring

/-- (p) The pointwise bound of the impulse by the exterior price, for every time. -/
theorem ctr_p {N : ℕ} {pad Cf cf : ℝ} {E : Env} {χ : ℝ → ℝ} {I : Step N} (hE : E.Good pad Cf cf)
    (ht : I.InTime E.T) (hχ : RadialCutoff χ) (back : Bool) (hN : 2 ≤ N)
    (hbig : 32 + 2 * Cf ≤ (N : ℝ)) (hh : 0 < I.h) (S : Finset (Fin N)) (Z : Config N) (t : ℝ) (i : Fin N) :
    ‖trpP I E χ back S Z t i‖ ≤ priceExtS I E χ (Step.dFlat N) back S Z i := by
  obtain ⟨hR, hRN⟩ := trp_dflat_facts hN
  have hε : 0 < E.ε N := by
    have hx0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    show 0 < (N : ℝ) ^ (-E.β)
    exact Real.rpow_pos_of_pos hx0 _
  obtain ⟨_, _, hu, _⟩ := price_step_ends ht back
  have hmem : ro_cl (I.from' back) (I.to' back) t ∈ Icc I.a I.b := hu ▸ (trp_clamp_mem ht back t).1
  have heq : trpP I E χ back S Z t i
      = (I.extImp E χ (Step.dFlat N) back Z S (ro_cl (I.from' back) (I.to' back) t) i).1 := by
    have htm' : ro_cl (I.from' back) (I.to' back) t ∈ uIcc (I.from' back) (I.to' back) :=
      (trp_clamp_mem ht back t).1
    unfold trpP Step.extImp impulseVec
    dsimp only
    refine intervalIntegral.integral_congr fun v hv => ?_
    have hv' : v ∈ uIcc (I.from' back) (I.to' back) := uIcc_subset_uIcc left_mem_uIcc htm' hv
    unfold priceExtRow
    dsimp only
    rw [ro_id hv']
  rw [heq]
  exact (norm_fst_le _).trans
    ((price_ext_uniform I E hE ht hN hh hbig χ hχ (Step.dFlat N) hR hRN hε back S Z).1 i _ hmem)

end ChaosF.Proofs
