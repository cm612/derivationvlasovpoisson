module

public import RieszChaos.ProofsB.PathwiseComparisonGoodSet
public import RieszChaos.Loss.PathLossGaussianSupport

/-!
# Pointwise-in-time pathwise comparison bound

The combined corrected pathwise predicate uses a small-time hypothesis for
all `t`.  Here the same combined bound is derived at one fixed time from the
frozen lintegral estimate and the bad-separation estimate, under the
small-time inequality only at that time.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProduct InnerProductSpace BigOperators ENNReal

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

variable {T : ℝ} {f : ℝ → Phase → ℝ}

theorem gaussianPathwiseComparison_pointwise_of_profile
    [IsFiniteMeasure (vlasovMeasure f 0)]
    (hbase : PathLossProfile T f) {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame 2 T f Φ)
    (m : ℕ → ℕ) (C3 γ Cb C6 : ℝ) (hCbpos : 0 < Cb) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : (N : ℕ) → ℝ → Config N → Config N),
        (∀ N : ℕ, IsRieszParticleFlow 2 (S N)) →
      ∀ (N : ℕ), 2 ≤ N → ∀ (t : ℝ), 0 < t → t ≤ T →
      ∀ (τ : ℝ), t / 2 ≤ τ → τ ≤ t →
      ∀ (l : ℕ) (F : GaussPLTestFamily (vlasovMeasure f 0) m C3 N l),
      ∀ (atest : Fin l → ℝ → Phase → ℝ),
        (∀ b : Fin l, IsBackwardTest 2 T f Φ (atest b) ∧
          atest b τ = F.φ b ∧
          ∀ s ∈ profileTimeInterval T,
            IsCbOneBound (atest b s) (Cb * (m N : ℝ) ^ 4)) →
        (l : ℝ) ≤ C6 * (m N : ℝ) ^ 6 →
        1 ≤ m N →
        ((m N : ℝ) ^ 2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤
          t * (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
            (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)) →
        (∫ Z0 : Config N,
            (if pathVN (S N) f (fun _ => 0) .gaussian t Z0 ≤ γ * Real.log (N : ℝ)
              then ∑ b : Fin l,
                |gaussPLVectorX Φ τ (F.φ) (S N τ Z0) b -
                  empiricalField (fun z : Phase => atest b 0 z) Z0|
              else 0) ∂(initialProductLaw (f 0) N)) ≤
          C * t * ((m N : ℕ) : ℝ) ^ 10 *
            (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
            (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) := by
  classical
  obtain ⟨Cf, hCf0, hCf⟩ := pathLoss_eq_field_truncated_p32_closed hbase hframe 1 one_pos
  obtain ⟨Csep, hCsep0, hCsep⟩ : GaussianSeparationEvent (f := f) T :=
    gaussianSeparationEvent_of_profile (T := T) hbase T
  let K : ℕ := Nat.ceil (max Cb 0 + 1)
  have hK1 : 0 < K := by
    have hle : max Cb 0 + 1 ≤ (K : ℝ) := Nat.le_ceil _
    have hpos : (0 : ℝ) < max Cb 0 + 1 := by positivity
    have hKR : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le hpos hle
    exact_mod_cast hKR
  have hK1le : 1 ≤ K := hK1
  have hCbK4 : Cb ≤ (K : ℝ) ^ 4 := by
    have hle : max Cb 0 + 1 ≤ (K : ℝ) := Nat.le_ceil _
    have hCb_le : Cb ≤ (K : ℝ) := by
      have h1 : Cb ≤ max Cb 0 := le_max_left _ _
      linarith
    have hKge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1le
    have hKle : (K : ℝ) ≤ (K : ℝ) ^ 4 := by
      have hpow : (K : ℝ) ^ 1 ≤ (K : ℝ) ^ 4 :=
        pow_le_pow_right₀ hKge1 (by norm_num)
      simpa using hpow
    exact le_trans hCb_le hKle
  let Cg : ℝ := Cf * (K : ℝ) ^ 4 * max C6 0
  let Cbad0 : ℝ := max C6 0 * (max C3 0 + max Cb 0) * Csep
  let Cconst : ℝ := Cg + Cbad0
  have hCg0 : 0 ≤ Cg := by
    dsimp [Cg]
    have h1 : 0 ≤ (K : ℝ) ^ 4 := pow_nonneg (Nat.cast_nonneg K) 4
    have h2 : 0 ≤ max C6 0 := le_max_right _ _
    positivity
  have hCbad00 : 0 ≤ Cbad0 := by
    dsimp [Cbad0]
    have h1 : 0 ≤ max C6 0 := le_max_right _ _
    have h2 : 0 ≤ max C3 0 + max Cb 0 := by
      have := le_max_right C3 0
      have := le_max_right Cb 0
      positivity
    positivity
  have hCconst0 : 0 ≤ Cconst := add_nonneg hCg0 hCbad00
  refine ⟨Cconst, hCconst0, ?_⟩
  intro S hS N hN t ht0 htT τ hτhalf hτt l F atest hback hl hm1 hsmallN
  have hτ0 : 0 ≤ τ := le_trans (by linarith : 0 ≤ t / 2) hτhalf
  have hτT : τ ≤ T := le_trans hτt htT
  let μ0 := initialProductLaw (f 0) N
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := by
    refine Real.log_nonneg ?_
    exact_mod_cast (show 1 ≤ N by omega)
  let W : ℝ := t * ((m N : ℕ) : ℝ) ^ 10 *
    (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
    (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)
  have hW_nn : 0 ≤ W := by
    dsimp [W]
    have h1 : 0 ≤ (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) :=
      Real.rpow_nonneg hNpos.le _
    have h2 : 0 ≤ (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) :=
      Real.rpow_nonneg hlogN_nn _
    have h3 : 0 ≤ ((m N : ℕ) : ℝ) ^ 10 := pow_nonneg (Nat.cast_nonneg _) 10
    positivity
  have hRHS_nn : 0 ≤ Cconst * W := mul_nonneg hCconst0 hW_nn
  by_cases hl0 : l = 0
  · subst hl0
    have hzero : ∀ Z0 : Config N,
        (if pathVN (S N) f (fun _ => 0) .gaussian t Z0 ≤ γ * Real.log (N : ℝ)
          then ∑ b : Fin 0,
            |gaussPLVectorX Φ τ (F.φ) (S N τ Z0) b -
              empiricalField (fun z : Phase => atest b 0 z) Z0|
          else 0) = 0 := by
      intro Z0
      by_cases hH : pathVN (S N) f (fun _ => 0) .gaussian t Z0 ≤ γ * Real.log (N : ℝ)
      · simp [hH]
      · simp [hH]
    have hres := m3p_integral_le_of_pointwise_zero (μ := μ0) hzero hRHS_nn
    simpa [μ0, W, mul_assoc] using hres
  · have hmNpos : (0 : ℕ) < m N := Nat.lt_of_lt_of_le Nat.zero_lt_one hm1
    let M : ℕ := K * m N
    have hM1 : 1 ≤ M := by
      have : 0 < M := Nat.mul_pos hK1 hmNpos
      omega
    have hA_M : ∀ b : Fin l, ∀ s ∈ Set.Icc (0 : ℝ) T,
        IsCbOneBound (atest b s) ((M : ℝ) ^ 4) := by
      intro b s hs
      have hsprof : s ∈ profileTimeInterval T :=
        ⟨hs.1, by linarith [hs.2, hbase.hT]⟩
      have hb := (hback b).2.2 s hsprof
      refine m3p_isCbOneBound_mono hb ?_
      have hMcast : (M : ℝ) = (K : ℝ) * ((m N : ℕ) : ℝ) := by simp [M]
      rw [hMcast, mul_pow]
      refine mul_le_mul_of_nonneg_right hCbK4 ?_
      exact pow_nonneg (Nat.cast_nonneg _) 4
    have hfield : ∀ b : Fin l, ∀ s ∈ Set.Icc (0 : ℝ) T,
        let Q := referenceLaw f (fun _ => 0) N .gaussian s
        let g : Config N → ℝ := fun z =>
          pathLossTruncatedTransportField T (S N) Φ (atest b) M s z
        Integrable (fun z => |g z| ^ (3 / 2 : ℝ)) Q ∧
        configLpNorm Q (3 / 2 : ℝ) g ≤ Cf * (M : ℝ) ^ 4 * (N : ℝ) ^ (-(1 / 6 : ℝ)) *
          (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) := by
      intro b s hs
      obtain ⟨hint, hnorm⟩ := hCf .gaussian (fun _ => 0)
        (fun hmix => absurd hmix (by decide)) N hN (S N) (hS N) s hs
        (atest b) (hback b).1 M hM1 (hA_M b s hs)
      exact ⟨hint, hnorm⟩
    have hfrozen := m3p_frozen_lintegral_bound (γ := γ) hbase hframe hN (hS N) m
      (C3 := C3) (Cb := Cb) ht0 htT hτ0 hτt F hback hM1 hA_M hCf0 hfield
      hCsep0 (fun t' ht' ht'T => hCsep S hS N hN t' ht' ht'T)
    let AbsSum : Config N → ℝ := fun Z0 =>
      ∑ b : Fin l,
        |gaussPLVectorX Φ τ (F.φ) (S N τ Z0) b -
          empiricalField (fun z : Phase => atest b 0 z) Z0|
    let Ffrozen : Config N → ℝ := fun Z0 =>
      if pathVN (S N) f (fun _ => 0) .gaussian t Z0 ≤ γ * Real.log (N : ℝ)
      then AbsSum Z0 else 0
    let RHSg : ℝ := Cf * (l : ℝ) * (M : ℝ) ^ 4 * t *
      (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
      (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)
    let Tbad : ℝ := (l : ℝ) * Real.sqrt (N : ℝ) *
      (max C3 0 * ((m N : ℕ) : ℝ) ^ 6 + max Cb 0 * ((m N : ℕ) : ℝ) ^ 4) *
      (Csep / (N : ℝ))
    have hRHSg_nn : 0 ≤ RHSg := by
      dsimp [RHSg]
      have h1 : 0 ≤ (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) :=
        Real.rpow_nonneg hNpos.le _
      have h2 : 0 ≤ (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) :=
        Real.rpow_nonneg hlogN_nn _
      positivity
    have hTbad_nn : 0 ≤ Tbad := by
      dsimp [Tbad]
      have h1 : 0 ≤ (l : ℝ) := Nat.cast_nonneg l
      have h2 : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
      have h3 : 0 ≤ max C3 0 * ((m N : ℕ) : ℝ) ^ 6 :=
        mul_nonneg (le_max_right _ _) (pow_nonneg (Nat.cast_nonneg _) 6)
      have h4 : 0 ≤ max Cb 0 * ((m N : ℕ) : ℝ) ^ 4 :=
        mul_nonneg (le_max_right _ _) (pow_nonneg (Nat.cast_nonneg _) 4)
      have h5 : 0 ≤ Csep / (N : ℝ) := by positivity
      positivity
    have hneg_eq : (∫⁻ Z0 : Config N, ENNReal.ofReal (Ffrozen Z0) ∂μ0)
        = ∫⁻ Z0 : Config N,
            Set.indicator {Z0 : Config N |
              pathVN (S N) f (fun _ => 0) .gaussian t Z0 ≤ γ * Real.log (N : ℝ)}
              (fun _ => (1 : ℝ≥0∞)) Z0 *
            ENNReal.ofReal (AbsSum Z0) ∂μ0 := by
      refine lintegral_congr fun Z0 => ?_
      by_cases hH : pathVN (S N) f (fun _ => 0) .gaussian t Z0 ≤ γ * Real.log (N : ℝ)
      · simp [Ffrozen, AbsSum, hH, Set.indicator_of_mem]
      · simp [Ffrozen, AbsSum, hH, Set.indicator_of_notMem]
    have hlin : (∫⁻ Z0 : Config N, ENNReal.ofReal (Ffrozen Z0) ∂μ0)
        ≤ ENNReal.ofReal (RHSg + Tbad) := by
      rw [hneg_eq]
      refine le_trans hfrozen ?_
      rw [ENNReal.ofReal_add hRHSg_nn hTbad_nn]
    have hFnn : ∀ Z0 : Config N, 0 ≤ Ffrozen Z0 := by
      intro Z0
      by_cases hH : pathVN (S N) f (fun _ => 0) .gaussian t Z0 ≤ γ * Real.log (N : ℝ)
      · simp only [Ffrozen, if_pos hH]
        exact Finset.sum_nonneg fun b _ => abs_nonneg _
      · simp only [Ffrozen]
        rw [if_neg hH]
    have hreal := m3p_integral_le_of_lintegral hFnn (add_nonneg hRHSg_nn hTbad_nn) hlin
    have hM4eq : (M : ℝ) ^ 4 = (K : ℝ) ^ 4 * ((m N : ℕ) : ℝ) ^ 4 := by
      have hMcast : (M : ℝ) = (K : ℝ) * ((m N : ℕ) : ℝ) := by simp [M]
      rw [hMcast, mul_pow]
    have hlM : (l : ℝ) * (M : ℝ) ^ 4 ≤ max C6 0 * (K : ℝ) ^ 4 * ((m N : ℕ) : ℝ) ^ 10 := by
      have hmN6_nn : 0 ≤ ((m N : ℕ) : ℝ) ^ 6 := pow_nonneg (Nat.cast_nonneg _) 6
      have hmN4_nn : 0 ≤ ((m N : ℕ) : ℝ) ^ 4 := pow_nonneg (Nat.cast_nonneg _) 4
      have hl' : (l : ℝ) ≤ max C6 0 * ((m N : ℕ) : ℝ) ^ 6 := by
        refine le_trans hl ?_
        exact mul_le_mul_of_nonneg_right (le_max_left C6 0) hmN6_nn
      have hstep := mul_le_mul_of_nonneg_right hl' (pow_nonneg (Nat.cast_nonneg M) 4)
      rw [hM4eq] at hstep ⊢
      calc (l : ℝ) * ((K : ℝ) ^ 4 * ((m N : ℕ) : ℝ) ^ 4)
          ≤ (max C6 0 * ((m N : ℕ) : ℝ) ^ 6) * ((K : ℝ) ^ 4 * ((m N : ℕ) : ℝ) ^ 4) := hstep
        _ = max C6 0 * (K : ℝ) ^ 4 * ((m N : ℕ) : ℝ) ^ 10 := by ring
    have hgood_le : RHSg ≤ Cg * W := by
      have hbase_le : Cf * (l : ℝ) * (M : ℝ) ^ 4 ≤ Cg * ((m N : ℕ) : ℝ) ^ 10 := by
        dsimp [Cg]
        calc Cf * (l : ℝ) * (M : ℝ) ^ 4
            = Cf * ((l : ℝ) * (M : ℝ) ^ 4) := by ring
          _ ≤ Cf * (max C6 0 * (K : ℝ) ^ 4 * ((m N : ℕ) : ℝ) ^ 10) :=
              mul_le_mul_of_nonneg_left hlM hCf0
          _ = Cf * (K : ℝ) ^ 4 * max C6 0 * ((m N : ℕ) : ℝ) ^ 10 := by ring
      have hweights_nn : 0 ≤ t * (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
          (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) := by
        have h1 : 0 ≤ (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) :=
          Real.rpow_nonneg hNpos.le _
        have h2 : 0 ≤ (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) :=
          Real.rpow_nonneg hlogN_nn _
        positivity
      dsimp [RHSg, W]
      calc Cf * (l : ℝ) * (M : ℝ) ^ 4 * t *
            (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
            (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)
          = (Cf * (l : ℝ) * (M : ℝ) ^ 4) *
              (t * (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
                (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)) := by ring
        _ ≤ (Cg * ((m N : ℕ) : ℝ) ^ 10) *
              (t * (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
                (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)) :=
              mul_le_mul_of_nonneg_right hbase_le hweights_nn
        _ = Cg * (t * ((m N : ℕ) : ℝ) ^ 10 *
              (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
              (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)) := by ring
    have hbad_le : Tbad ≤ Cbad0 * ((m N : ℕ) : ℝ) ^ 12 * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
      dsimp [Tbad, Cbad0]
      exact m3p_Bcrude_le (N := N) hN m (C3 := C3) (Cb := Cb) (C6 := C6) hCsep0 hl
    have hbad_target : Cbad0 * ((m N : ℕ) : ℝ) ^ 12 * (N : ℝ) ^ (-(1 / 2 : ℝ))
        ≤ Cbad0 * W := by
      have hmN10_nn : 0 ≤ ((m N : ℕ) : ℝ) ^ 10 :=
        pow_nonneg (Nat.cast_nonneg _) 10
      have hmul := mul_le_mul_of_nonneg_left hsmallN
        (mul_nonneg hCbad00 hmN10_nn)
      have hleft : (Cbad0 * ((m N : ℕ) : ℝ) ^ 10) *
            (((m N : ℕ) : ℝ) ^ 2 * (N : ℝ) ^ (-(1 / 2 : ℝ)))
          = Cbad0 * ((m N : ℕ) : ℝ) ^ 12 * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
      have hright : (Cbad0 * ((m N : ℕ) : ℝ) ^ 10) *
            (t * (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
              (Real.log (N : ℝ)) ^ (2 / 3 : ℝ))
          = Cbad0 * W := by dsimp [W]; ring
      rw [hleft, hright] at hmul
      exact hmul
    have hsum_le : RHSg + Tbad ≤ Cconst * W := by
      calc RHSg + Tbad ≤ Cg * W + Cbad0 * W :=
            add_le_add hgood_le (le_trans hbad_le hbad_target)
        _ = Cconst * W := by dsimp [Cconst]; ring
    have hres := le_trans hreal hsum_le
    simpa [Ffrozen, AbsSum, μ0, W, mul_assoc] using hres

end RieszChaos.ProofsB
