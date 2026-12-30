module

public import RieszChaos.ProofsB.E4DiscSup.E4DiscSupIncMain
public import RieszChaos.ProofsB.E4DiscSup.E4DiscSupCont
public import RieszChaos.ProofsB.ECFullEnvelope
public import RieszChaos.ProofsB.EcQSup
public import RieszChaos.ProofsB.M2TruncatedL2Reduction
public import RieszChaos.ProofsB.E4Inc.E4ScaleLedger
public import RieszChaos.ProofsB.ECRate

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.E3 RieszChaos.ProofsB.E4Inc

set_option maxHeartbeats 790000 in
/-- `ENNReal.ofReal` preserves the supremum of a bounded-above real family. -/
lemma ofReal_sSup_eq_sSup_ofReal {ι : Type*} [Nonempty ι] {g : ι → ℝ}
    (hB : BddAbove (Set.range g)) :
    ENNReal.ofReal (sSup (Set.range g)) =
      sSup (Set.range fun i => ENNReal.ofReal (g i)) := by
  apply le_antisymm
  · rcases eq_top_or_lt_top (sSup (Set.range fun i => ENNReal.ofReal (g i))) with htop | hlt
    · rw [htop]; exact le_top
    · have hne_top := ne_top_of_lt hlt
      have hle : sSup (Set.range g) ≤
          (sSup (Set.range fun i => ENNReal.ofReal (g i))).toReal := by
        refine csSup_le ⟨_, ⟨Classical.arbitrary ι, rfl⟩⟩ ?_
        rintro _ ⟨i, rfl⟩
        have h1 : ENNReal.ofReal (g i) ≤ sSup (Set.range fun j => ENNReal.ofReal (g j)) :=
          le_csSup ⟨⊤, by intro _ _; exact le_top⟩ ⟨i, rfl⟩
        exact (ENNReal.ofReal_le_iff_le_toReal hne_top).mp h1
      calc ENNReal.ofReal (sSup (Set.range g))
          ≤ ENNReal.ofReal (sSup (Set.range fun i => ENNReal.ofReal (g i))).toReal :=
            ENNReal.ofReal_le_ofReal hle
        _ = sSup (Set.range fun i => ENNReal.ofReal (g i)) := ENNReal.ofReal_toReal hne_top
  · refine sSup_le ?_
    rintro _ ⟨i, rfl⟩
    exact ENNReal.ofReal_le_ofReal (le_csSup hB ⟨i, rfl⟩)

set_option maxHeartbeats 790000 in
/-- `ExactCoulombDiscardedQuadraticSupBound` for every exact-Coulomb setup
and horizon `T ≤ T0`. -/
theorem exactCoulombDiscardedQuadraticSupBound_proved
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0) :
    ExactCoulombDiscardedQuadraticSupBound D T := by
  have hσ0 : 0 < σ := D.base.hσ0
  have hσ6 : σ < 1 / 6 := D.base.hσ
  have hσle1 : σ ≤ 1 := by linarith
  have hT00 : 0 < T0 := D.base.hT0
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  obtain ⟨Cinc, hCinc0, hincN⟩ := discardedQuadratic_increment_bound D hTpos hT
  obtain ⟨Cσ, hCσ0, hCσ⟩ := sqrtL_log_ratio_bound (σ := σ) hTpos hσ0
  let Cbase : ℝ := 10 * Cinc * Cσ
  have hCbase0 : 0 ≤ Cbase := by
    dsimp [Cbase]
    exact mul_nonneg (mul_nonneg (by norm_num) hCinc0) hCσ0
  -- eventual absorption of the logarithmic factor
  have hsum_tend : Tendsto (fun N : ℕ =>
      (1 + Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (-σ)) atTop (𝓝 0) := by
    have h := tendsto_rpow_mul_log_pow_mul_rpow_neg (γ := 0) (δ := σ) (C := 1) (k := 2)
      (by norm_num) (le_refl (0 : ℝ)) hσ0
    simpa using h
  have hlog_ev : ∀ᶠ N : ℕ in atTop, (1 + Real.log (N : ℝ)) ^ 2 ≤ (N : ℝ) ^ σ := by
    filter_upwards [hsum_tend.eventually (gt_mem_nhds zero_lt_one),
      Filter.eventually_ge_atTop 1] with N hlt hN1
    have hNposN : 0 < N := by omega
    have hNpos : 0 < (N : ℝ) := by exact_mod_cast hNposN
    have hNpow_pos : 0 < (N : ℝ) ^ σ := Real.rpow_pos_of_pos hNpos _
    have hquot : (1 + Real.log (N : ℝ)) ^ 2 / (N : ℝ) ^ σ < 1 := by
      have hmul : (1 + Real.log (N : ℝ)) ^ 2 * ((N : ℝ) ^ σ)⁻¹ < 1 := by
        have heq : (1 + Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (-σ) =
            (1 + Real.log (N : ℝ)) ^ 2 * ((N : ℝ) ^ σ)⁻¹ := by
          rw [Real.rpow_neg (Nat.cast_nonneg N) σ]
        rwa [heq] at hlt
      rw [div_eq_mul_inv]
      exact hmul
    have hlt' : (1 + Real.log (N : ℝ)) ^ 2 < (N : ℝ) ^ σ :=
      (div_lt_one hNpow_pos).mp hquot
    exact le_of_lt hlt'
  refine ⟨Cbase, hCbase0, ?_⟩
  filter_upwards [hincN, hlog_ev, Filter.eventually_ge_atTop 2] with N hincN' hlogN hN2
  intro s hs
  have hN1 : 1 ≤ N := by omega
  have hNposN : 0 < N := by omega
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast hNposN
  have hdpos : 0 < softCutoffScale σ N := softCutoffScale_pos hNposN
  have hsT0 : s ∈ softTimeInterval T0 := ⟨hs.1, hs.2.trans hT⟩
  have hsT : s ≤ T := hs.2
  have hlog0 : 0 ≤ Real.log (1 / softCutoffScale σ N) :=
    log_one_div_softCutoffScale_nonneg hσ0 hN1
  let Llog : ℝ := 1 + Real.log (1 / softCutoffScale σ N)
  have hLnonneg : 0 ≤ Llog := by dsimp [Llog]; linarith
  let A : ℝ := Cinc * exactTruncationScale N * Real.sqrt Llog
  have hA0 : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg (mul_nonneg hCinc0 (exactTruncationScale_nonneg N))
      (Real.sqrt_nonneg _)
  let Dval : ℝ := 10 * Cσ * (1 + Real.log (N : ℝ))
  have hDval0 : 0 ≤ Dval := by
    dsimp [Dval]
    have hlogN0 : 0 ≤ Real.log (N : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega) : (1 : ℝ) ≤ N)
    exact mul_nonneg (mul_nonneg (by norm_num) hCσ0) (by linarith)
  haveI hprob : IsProbabilityMeasure (productLaw f s N) := by
    rw [show productLaw f s N = Measure.pi (fun _ : Fin N => vlasovMeasure f s) from rfl]
    haveI hprob_s : IsProbabilityMeasure (vlasovMeasure f s) :=
      soft_isProbabilityMeasure hf hT00 D.frame hsT0
    infer_instance
  let Efun : Config N → ℝ → ℝ := fun Z t => exactCoulombDiscQuadraticTerm D N s t Z
  -- self-zero at the diagonal
  have hzero : ∀ Z : Config N, Efun Z s = 0 := by
    intro Z
    dsimp only [Efun]
    unfold exactCoulombDiscQuadraticTerm
    have hdiag : ∀ z z' : Phase,
        exactCoulombBackwardDiscardedQuadraticKernel D N s s z z' = 0 := by
      intro z z'
      unfold exactCoulombBackwardDiscardedQuadraticKernel exactCoulombBackwardQuadraticKernelOf
        kernelComposition
      have hP0 : ∀ w w' : Phase,
          D.ops.Pkernel N s s (D.Φ 0 s w) (D.Φ 0 s w') = 0 :=
        fun w w' => ec_Pkernel_diagonal_zero D hN1 hsT0 (D.Φ 0 s w) (D.Φ 0 s w')
      simp [hP0]
    unfold pairKernelAverage
    simp [hdiag]
  -- continuity in terminal time
  have hcont : ∀ Z : Config N, ContinuousOn (fun t => Efun Z t) (Set.Icc s T) := by
    intro Z
    exact exactCoulombDiscQuadraticTerm_continuousOn D hT hN1 hs Z
  -- measurability at each fixed terminal time
  have hmeas : ∀ t ∈ Set.Icc s T,
      AEMeasurable (fun Z : Config N => Efun Z t) (productLaw f s N) := by
    intro t ht
    have htT0 : t ∈ softTimeInterval T0 := ⟨le_trans hs.1 ht.1, ht.2.trans hT⟩
    exact (exactCoulombDiscQuadraticTerm_measurable_in_Z D hN1 hsT0 htT0).aemeasurable
  -- increment bound in the exact dyadic shape
  have hinc : ∀ t t' : ℝ, s ≤ t → t ≤ t' → t' ≤ T →
      (∫⁻ Z : Config N,
          ENNReal.ofReal ((Efun Z t' - Efun Z t) ^ 2) ∂(productLaw f s N)) ≤
        ENNReal.ofReal
          ((A * min (Real.sqrt (t' - t))
            ((t' - t) / Real.sqrt (softCutoffScale σ N))) ^ 2) := by
    intro t t' hst htt' ht'T
    have htIcc : t ∈ Set.Icc s T := ⟨hst, htt'.trans ht'T⟩
    have ht'Icc : t' ∈ Set.Icc s T := ⟨le_trans hst htt', ht'T⟩
    have h := hincN' s hs t htIcc t' ⟨htt', ht'T⟩
    simpa [A, Llog, Efun] using h
  -- dyadic summation bound
  have hD : ∀ K : ℕ,
      (∑ k ∈ Finset.range K, Real.sqrt (2 * (2 : ℝ) ^ k) *
        min (Real.sqrt (dyadLen (T - s) k))
          (dyadLen (T - s) k / Real.sqrt (softCutoffScale σ N))) ≤ Dval := by
    intro K
    have hL0 : 0 ≤ T - s := sub_nonneg.mpr hsT
    have hLleT : T - s ≤ T := by linarith [hs.1]
    have hsum := dyadic_weighted_sum_le_nonneg (L := T - s)
      (d := softCutoffScale σ N) hL0 hdpos K
    have hratio := hCσ N hN2 (T - s) hL0 hLleT
    calc (∑ k ∈ Finset.range K, Real.sqrt (2 * (2 : ℝ) ^ k) *
          min (Real.sqrt (dyadLen (T - s) k))
            (dyadLen (T - s) k / Real.sqrt (softCutoffScale σ N)))
        ≤ 10 * Real.sqrt (T - s) *
            (1 + |Real.log ((T - s) / softCutoffScale σ N)|) := hsum
      _ ≤ 10 * (Cσ * (1 + Real.log (N : ℝ))) := by
          have hm := mul_le_mul_of_nonneg_left hratio (by norm_num : (0 : ℝ) ≤ 10)
          nlinarith
      _ = Dval := by dsimp [Dval]; ring
  have hdyad := dyadic_terminalSup_l2_le_clamped
    (μ := productLaw f s N) (E := Efun)
    (s := s) (T := T) (d := softCutoffScale σ N) (A := A) (D := Dval)
    hsT hdpos hA0 hzero hcont hmeas hinc hD
  -- real-valued terminal supremum
  haveI : Nonempty (Set.Icc s T) := ⟨⟨s, le_rfl, hsT⟩⟩
  let G : Config N → ℝ := fun Z =>
    sSup (Set.range fun t : Set.Icc s T => |Efun Z t.1|)
  have hbdd : ∀ Z : Config N,
      BddAbove (Set.range fun t : Set.Icc s T => |Efun Z t.1|) := by
    intro Z
    have h1 : BddAbove (((fun t : ℝ => |Efun Z t|) '' Set.Icc s T)) :=
      isCompact_Icc.bddAbove_image ((hcont Z).abs)
    have hset : Set.range (fun t : Set.Icc s T => |Efun Z t.1|) =
        (fun t : ℝ => |Efun Z t|) '' Set.Icc s T := by
      ext y
      constructor
      · rintro ⟨t, rfl⟩; exact ⟨t.1, t.2, rfl⟩
      · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, ht⟩, rfl⟩
    rwa [hset]
  have hG_nonneg : ∀ Z : Config N, 0 ≤ G Z := by
    intro Z
    have hmem : |Efun Z s| ∈ Set.range fun t : Set.Icc s T => |Efun Z t.1| :=
      ⟨⟨s, le_rfl, hsT⟩, rfl⟩
    exact le_trans (abs_nonneg _) (le_csSup (hbdd Z) hmem)
  have hS_eq : ∀ Z : Config N, ecQuadDiscSup D T N s Z = ENNReal.ofReal (G Z) := by
    intro Z
    have hfun : (fun t : Set.Icc s T => ENNReal.ofReal
        |pairKernelAverage
          (exactCoulombBackwardDiscardedQuadraticKernel D N s t.1) Z|) =
        fun t : Set.Icc s T => ENNReal.ofReal |Efun Z t.1| := by
      funext t
      rfl
    dsimp only [ecQuadDiscSup, G]
    rw [hfun]
    exact (ofReal_sSup_eq_sSup_ofReal (hbdd Z)).symm
  have hS_meas : Measurable (fun Z : Config N => ecQuadDiscSup D T N s Z) :=
    ecQuadDiscSup_measurable D hT hN1 hs
  have hG_meas : Measurable G := by
    have hEq : G = fun Z : Config N => (ecQuadDiscSup D T N s Z).toReal := by
      funext Z
      rw [hS_eq Z]
      exact (ENNReal.toReal_ofReal (hG_nonneg Z)).symm
    rw [hEq]
    exact hS_meas.ennreal_toReal
  have hL1_le := lintegral_abs_le_sqrt_sq (μ := productLaw f s N)
    (g := G) hG_meas.aemeasurable
  have hleft : (∫⁻ Z : Config N, ENNReal.ofReal |G Z| ∂(productLaw f s N)) =
      ∫⁻ Z : Config N, ecQuadDiscSup D T N s Z ∂(productLaw f s N) := by
    apply lintegral_congr
    intro Z
    rw [abs_of_nonneg (hG_nonneg Z), hS_eq Z]
  have hsq_integral : (∫⁻ Z : Config N, ENNReal.ofReal ((G Z) ^ 2)
        ∂(productLaw f s N)) =
      ∫⁻ Z : Config N, (ecQuadDiscSup D T N s Z) ^ 2 ∂(productLaw f s N) := by
    apply lintegral_congr
    intro Z
    rw [hS_eq Z]
    exact ENNReal.ofReal_pow (hG_nonneg Z) 2
  have hdyad' : (∫⁻ Z : Config N, (ecQuadDiscSup D T N s Z) ^ 2
        ∂(productLaw f s N)) ≤ ENNReal.ofReal ((A * Dval) ^ 2) := by
    simpa [Efun, ecQuadDiscSup, exactCoulombDiscQuadraticTerm] using hdyad
  have hL1_bound : (∫⁻ Z : Config N, ecQuadDiscSup D T N s Z
        ∂(productLaw f s N)) ≤ ENNReal.ofReal (A * Dval) := by
    have h1 := hL1_le
    rw [hleft, hsq_integral] at h1
    calc (∫⁻ Z : Config N, ecQuadDiscSup D T N s Z ∂(productLaw f s N))
        ≤ (∫⁻ Z : Config N, (ecQuadDiscSup D T N s Z) ^ 2
            ∂(productLaw f s N)) ^ (1 / 2 : ℝ) := h1
      _ ≤ (ENNReal.ofReal ((A * Dval) ^ 2)) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow hdyad' (by norm_num)
      _ = ENNReal.ofReal (A * Dval) := by
          have hAD0 : 0 ≤ A * Dval := mul_nonneg hA0 hDval0
          rw [ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hAD0 2) (by norm_num)]
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul hAD0]
          norm_num
  -- absorb `A * Dval` into `Cbase * a / d`
  have hlogle : Llog ≤ 1 + Real.log (N : ℝ) := by
    dsimp [Llog]
    have h1 := log_one_div_softCutoffScale_le hσ0 hσle1 hN1
    linarith
  have hlogN1 : 1 ≤ 1 + Real.log (N : ℝ) := by
    have := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega) : (1 : ℝ) ≤ N)
    linarith
  have hsqrt_le : Real.sqrt Llog ≤ 1 + Real.log (N : ℝ) := by
    calc Real.sqrt Llog ≤ Real.sqrt (1 + Real.log (N : ℝ)) := Real.sqrt_le_sqrt hlogle
      _ ≤ 1 + Real.log (N : ℝ) := by
        have hx0 : 0 ≤ 1 + Real.log (N : ℝ) := by linarith
        have hsq := Real.sq_sqrt hx0
        have hs0 := Real.sqrt_nonneg (1 + Real.log (N : ℝ))
        nlinarith [hsq, hlogN1]
  have hAD_target : A * Dval ≤
      Cbase * exactTruncationScale N / softCutoffScale σ N := by
    have hstep1 : A * Dval = Cbase * exactTruncationScale N *
        Real.sqrt Llog * (1 + Real.log (N : ℝ)) := by
      dsimp [A, Dval, Cbase]; ring
    have hstep2 : A * Dval ≤ Cbase * exactTruncationScale N *
        (1 + Real.log (N : ℝ)) ^ 2 := by
      rw [hstep1]
      have hcoef : 0 ≤ Cbase * exactTruncationScale N * (1 + Real.log (N : ℝ)) :=
        mul_nonneg (mul_nonneg hCbase0 (exactTruncationScale_nonneg N)) (by linarith)
      calc Cbase * exactTruncationScale N * Real.sqrt Llog *
            (1 + Real.log (N : ℝ))
          = (Cbase * exactTruncationScale N * (1 + Real.log (N : ℝ))) *
              Real.sqrt Llog := by ring
        _ ≤ (Cbase * exactTruncationScale N * (1 + Real.log (N : ℝ))) *
              (1 + Real.log (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hsqrt_le hcoef
        _ = Cbase * exactTruncationScale N *
              (1 + Real.log (N : ℝ)) ^ 2 := by ring
    have hstep3 : Cbase * exactTruncationScale N *
          (1 + Real.log (N : ℝ)) ^ 2 ≤
        Cbase * exactTruncationScale N * (N : ℝ) ^ σ :=
      mul_le_mul_of_nonneg_left hlogN
        (mul_nonneg hCbase0 (exactTruncationScale_nonneg N))
    have hstep4 : Cbase * exactTruncationScale N * (N : ℝ) ^ σ =
        Cbase * exactTruncationScale N / softCutoffScale σ N := by
      rw [← softCutoffScale_inv_eq_rpow hNposN, div_eq_mul_inv]
    exact hstep2.trans (hstep3.trans_eq hstep4)
  calc (∫⁻ Z : Config N, ecQuadDiscSup D T N s Z
        ∂(productLaw f s N))
      ≤ ENNReal.ofReal (A * Dval) := hL1_bound
    _ ≤ ENNReal.ofReal (Cbase * exactTruncationScale N / softCutoffScale σ N) :=
        ENNReal.ofReal_le_ofReal hAD_target

end RieszChaos.ProofsB
