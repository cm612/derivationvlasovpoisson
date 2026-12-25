module

public import RieszChaos.ProofsB.PathwiseComparisonEstimate

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProduct InnerProductSpace BigOperators ENNReal

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

variable {T : ℝ} {f : ℝ → Phase → ℝ}


section AssemblyHelpers

variable {T : ℝ} {f : ℝ → Phase → ℝ}

lemma m3p_integral_le_of_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : α → ℝ} (hFnn : ∀ x, 0 ≤ F x) {B : ℝ} (hB : 0 ≤ B)
    (hlin : (∫⁻ x, ENNReal.ofReal (F x) ∂μ) ≤ ENNReal.ofReal B) :
    ∫ x, F x ∂μ ≤ B := by
  classical
  by_cases hm : AEStronglyMeasurable F μ
  · rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hFnn) hm]
    exact ENNReal.toReal_le_of_le_ofReal hB hlin
  · rw [integral_undef]
    · exact hB
    · exact fun hi => hm hi.aestronglyMeasurable

lemma m3p_integral_le_of_pointwise_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : α → ℝ} (h0 : ∀ x, F x = 0) {B : ℝ} (hB : 0 ≤ B) :
    ∫ x, F x ∂μ ≤ B := by
  have hF : F = fun _ => 0 := funext h0
  rw [hF, integral_zero]
  exact hB

lemma m3p_isCbOneBound_mono {a : Phase → ℝ} {A A' : ℝ} (h : IsCbOneBound a A)
    (hle : A ≤ A') : IsCbOneBound a A' :=
  ⟨le_trans h.1 hle, h.2.1, fun z => le_trans (h.2.2 z) hle⟩

lemma m3p_isCbOneBound_eq_zero {a : Phase → ℝ} (h : IsCbOneBound a 0) :
    ∀ z : Phase, a z = 0 := by
  intro z
  have hz := h.2.2 z
  have h1 : |a z| ≤ 0 := by
    have := abs_nonneg (a z)
    have hnorm := norm_nonneg (fderiv ℝ a z)
    linarith
  exact abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _))

lemma m3p_pathLossFieldObservable_eq_zero_of_zero_test
    {N : ℕ} {Φ : ℝ → ℝ → Phase → Phase} {a : ℝ → Phase → ℝ}
    (hzero : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, a t z = 0)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (Z : Config N) :
    pathLossFieldObservable Φ a t Z = 0 := by
  unfold pathLossFieldObservable pulledBackEmpiricalField empiricalField
    vlasovPullback
  have hsum : (∑ i : Fin N, a t (backwardCharacteristic Φ t (Z i))) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    exact hzero t ht _
  rw [hsum, mul_zero]

lemma m3p_pathLossTransportDerivative_eq_zero_of_zero_test
    {N : ℕ} {S : ℝ → Config N → Config N} {Φ : ℝ → ℝ → Phase → Phase}
    {a : ℝ → Phase → ℝ}
    (hzero : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, a t z = 0)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) (Z : Config N) :
    pathLossTransportDerivative T S (pathLossFieldObservable Φ a) s Z = 0 := by
  unfold pathLossTransportDerivative
  have hfun : Set.EqOn (fun t : ℝ => pathLossFieldObservable Φ a t (S (t - s) Z))
      (fun _ => (0 : ℝ)) (profileTimeInterval T) := by
    intro t ht
    exact m3p_pathLossFieldObservable_eq_zero_of_zero_test hzero ht (S (t - s) Z)
  have hzero_s : pathLossFieldObservable Φ a s (S (s - s) Z) = 0 :=
    m3p_pathLossFieldObservable_eq_zero_of_zero_test hzero hs _
  have hEq := derivWithin_congr (f₁ := Function.const ℝ (0 : ℝ))
    (f := fun t : ℝ => pathLossFieldObservable Φ a t (S (t - s) Z))
    (s := profileTimeInterval T) (x := s)
    (fun t ht => (hfun ht).symm) hzero_s.symm
  rw [← hEq, derivWithin_const]
  simp

lemma m3p_pathLossTruncatedTransportField_eq_zero_of_zero_test
    {N : ℕ} {S : ℝ → Config N → Config N} {Φ : ℝ → ℝ → Phase → Phase}
    {a : ℝ → Phase → ℝ}
    (hzero : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, a t z = 0)
    (m : ℕ) {s : ℝ} (hs : s ∈ profileTimeInterval T) (Z : Config N) :
    pathLossTruncatedTransportField T S Φ a m s Z = 0 := by
  unfold pathLossTruncatedTransportField
  split_ifs with hsep
  · exact m3p_pathLossTransportDerivative_eq_zero_of_zero_test hzero hs Z
  · rfl

end AssemblyHelpers


section TransportPredicate

variable {Φ : ℝ → ℝ → Phase → Phase}

lemma m3p_integral_bound_of_dominated
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ)
    {N : ℕ} (hN : 2 ≤ N) {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    {t τ γ : ℝ} (ht0 : 0 < t) (htT : t ≤ T) (hτ0 : 0 ≤ τ) (hτt : τ ≤ t)
    {l : ℕ} {atest : Fin l → ℝ → Phase → ℝ}
    (ha : ∀ b : Fin l, IsBackwardTest 2 T f Φ (atest b))
    {M : ℕ} (hM : 1 ≤ M)
    (hA : ∀ b : Fin l, ∀ s ∈ Set.Icc (0 : ℝ) T,
      IsCbOneBound (atest b s) ((M : ℝ) ^ 4))
    {Cf : ℝ} (hCf0 : 0 ≤ Cf)
    (hfield : ∀ b : Fin l, ∀ s ∈ Set.Icc (0 : ℝ) T,
      let Q := referenceLaw f (fun _ => 0) N .gaussian s
      let g : Config N → ℝ := fun z =>
        pathLossTruncatedTransportField T S Φ (atest b) M s z
      Integrable (fun z => |g z| ^ (3 / 2 : ℝ)) Q ∧
      configLpNorm Q (3 / 2 : ℝ) g ≤ Cf * (M : ℝ) ^ 4 * (N : ℝ) ^ (-(1 / 6 : ℝ)) *
        (Real.log (N : ℝ)) ^ (2 / 3 : ℝ))
    {F : Config N → ℝ} (hFnn : ∀ Z0, 0 ≤ F Z0)
    (hFG : ∀ Z0 : Config N, F Z0 ≤
      if pathVN S f (fun _ => 0) .gaussian t Z0 ≤ γ * Real.log (N : ℝ)
      then ∑ b : Fin l, ∫ s in (0 : ℝ)..τ,
        |pathLossTruncatedTransportField T S Φ (atest b) M s (S s Z0)|
      else 0) :
    (∫ Z0, F Z0 ∂(initialProductLaw (f 0) N))
      ≤ Cf * (l : ℝ) * (M : ℝ) ^ 4 * t *
          (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
          (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) := by
  classical
  let μ0 := initialProductLaw (f 0) N
  let H : Set (Config N) := {Z0 : Config N |
    pathVN S f (fun _ => 0) .gaussian t Z0 ≤ γ * Real.log (N : ℝ)}
  let SumInt : Config N → ℝ := fun Z0 =>
    ∑ b : Fin l, ∫ s in (0 : ℝ)..τ,
      |pathLossTruncatedTransportField T S Φ (atest b) M s (S s Z0)|
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := by
    refine Real.log_nonneg ?_
    exact_mod_cast (show 1 ≤ N by omega)
  let B : ℝ := Cf * (l : ℝ) * (M : ℝ) ^ 4 * t *
    (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
    (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)
  have hB0 : 0 ≤ B := by
    dsimp [B]
    have h1 : 0 ≤ (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) :=
      Real.rpow_nonneg hNpos.le _
    have h2 : 0 ≤ (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) :=
      Real.rpow_nonneg hlogN_nn _
    positivity
  have hHmeas : MeasurableSet H :=
    measurableSet_le (measurable_pathVN_of_profile hbase continuous_const
      (fun _ => le_rfl) hN hS htT) measurable_const
  have hFG' : ∀ Z0 : Config N, F Z0 ≤ if Z0 ∈ H then SumInt Z0 else 0 := by
    intro Z0
    by_cases hZH : Z0 ∈ H
    · have := hFG Z0
      have hHval : (pathVN S f (fun _ => 0) .gaussian t Z0 ≤ γ * Real.log (N : ℝ)) := hZH
      simp only [hHval, if_true] at this
      simp [hZH, SumInt, this]
    · have hnot : ¬ (pathVN S f (fun _ => 0) .gaussian t Z0 ≤ γ * Real.log (N : ℝ)) := hZH
      have := hFG Z0
      simp only [hnot, if_false] at this
      simp [hZH, this]
  have hG_lin : (∫⁻ Z0, ENNReal.ofReal
        (if Z0 ∈ H then SumInt Z0 else 0) ∂μ0)
      ≤ ENNReal.ofReal B := by
    have hcongr : (∫⁻ Z0, ENNReal.ofReal (if Z0 ∈ H then SumInt Z0 else 0) ∂μ0)
        = ∫⁻ Z0, Set.indicator H (fun _ => (1 : ℝ≥0∞)) Z0 *
            ENNReal.ofReal (SumInt Z0) ∂μ0 := by
      refine lintegral_congr fun Z0 => ?_
      by_cases hZH : Z0 ∈ H
      · simp [hZH, Set.indicator_of_mem]
      · simp [hZH, Set.indicator_of_notMem]
    rw [hcongr]
    have hmain := m3p_lintegral_sum_time_bound (γ := γ) hbase hframe hN hS ht0 htT hτ0 hτt
      ha hM hA hCf0 hfield
    simpa [H, SumInt, B, μ0] using hmain
  have hlinF : (∫⁻ Z0, ENNReal.ofReal (F Z0) ∂μ0) ≤ ENNReal.ofReal B := by
    refine le_trans ?_ hG_lin
    refine lintegral_mono fun Z0 => ENNReal.ofReal_le_ofReal (hFG' Z0)
  have hres := m3p_integral_le_of_lintegral hFnn hB0 hlinF
  simpa [B, μ0] using hres

end TransportPredicate


lemma m3p_isCollisionFree_of_sep {N : ℕ}
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    {τ : ℝ} (hτ0 : 0 ≤ τ) {Z0 : Config N}
    (hsep : ∀ s ∈ Set.Icc (0 : ℝ) τ,
      minSeparationAtLeast ((N : ℝ) ^ (-(3 : ℝ))) (S s Z0)) :
    IsCollisionFree Z0 := by
  intro i j hij hpos_eq
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) τ := ⟨le_rfl, hτ0⟩
  have hs := hsep 0 h0 i j hij
  rw [hS.zero Z0, hpos_eq, sub_self, norm_zero] at hs
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    -- if N = 0 then Fin N is empty and `i` does not exist; derive from `i`
    exact_mod_cast (Nat.pos_of_ne_zero (fun hN0 => by subst hN0; exact Fin.elim0 i))
  have hpos : 0 < (N : ℝ) ^ (-(3 : ℝ)) := Real.rpow_pos_of_pos hNpos _
  linarith

theorem gaussianPathwiseComparisonTransportIntegralBound_of_profile
    [IsFiniteMeasure (vlasovMeasure f 0)]
    (hbase : PathLossProfile T f) {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame 2 T f Φ)
    (m : ℕ → ℕ) (C3 γ Cb C6 : ℝ) :
    GaussianPathwiseComparisonTransportIntegralBound (T := T) (f := f)
      Φ m C3 γ Cb C6 := by
  classical
  obtain ⟨Cf, hCf0, hCf⟩ := pathLoss_eq_field_truncated_p32_closed hbase hframe 1 one_pos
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
      have hpow : (K : ℝ) ^ 1 ≤ (K : ℝ) ^ 4 := by
        refine pow_le_pow_right₀ hKge1 (by norm_num)
      simpa using hpow
    exact le_trans hCb_le hKle
  let Cconst : ℝ := Cf * (K : ℝ) ^ 4 * max C6 0
  have hCconst0 : 0 ≤ Cconst := by
    dsimp [Cconst]
    have h1 : 0 ≤ (K : ℝ) ^ 4 := pow_nonneg (Nat.cast_nonneg K) 4
    have h2 : 0 ≤ max C6 0 := le_max_right _ _
    positivity
  refine ⟨Cconst, hCconst0, ?_⟩
  intro S hS N hN t ht0 htT τ hτhalf hτt l F atest hback hl
  have hτ0 : 0 ≤ τ := le_trans (by linarith : 0 ≤ t / 2) hτhalf
  have hτT : τ ≤ T := le_trans hτt htT
  let μ0 := initialProductLaw (f 0) N
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := by
    refine Real.log_nonneg ?_
    exact_mod_cast (show 1 ≤ N by omega)
  have hRHS_nn : 0 ≤ Cconst * t * ((m N : ℕ) : ℝ) ^ 10 *
      (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
      (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) := by
    have h1 : 0 ≤ (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) :=
      Real.rpow_nonneg hNpos.le _
    have h2 : 0 ≤ (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) :=
      Real.rpow_nonneg hlogN_nn _
    have h3 : 0 ≤ ((m N : ℕ) : ℝ) ^ 10 := pow_nonneg (Nat.cast_nonneg _) 10
    positivity
  by_cases hl0 : l = 0
  · subst hl0
    have hzero : ∀ Z0 : Config N,
        (if pathVN (S N) f (fun _ => 0) .gaussian t Z0 ≤ γ * Real.log (N : ℝ)
          then
            if (∀ s ∈ Set.Icc (0 : ℝ) τ,
                minSeparationAtLeast ((N : ℝ) ^ (-(3 : ℝ))) (S N s Z0)) then
              ∑ b : Fin 0, ∫ s in (0 : ℝ)..τ,
                |pathLossTruncatedTransportField T (S N) Φ (atest b) (m N) s (S N s Z0)|
            else 0
          else 0) = 0 := by
      intro Z0
      by_cases hH : pathVN (S N) f (fun _ => 0) .gaussian t Z0 ≤ γ * Real.log (N : ℝ)
      · simp [hH]
      · simp [hH]
    exact m3p_integral_le_of_pointwise_zero hzero hRHS_nn
  · have hlpos : 0 < (l : ℝ) := by
      have : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr hl0
      exact_mod_cast this
    have hmN0 : m N ≠ 0 := by
      intro h0
      have hle : (l : ℝ) ≤ C6 * ((0 : ℕ) : ℝ) ^ 6 := by
        simpa [h0] using hl
      have : (l : ℝ) ≤ 0 := by simpa using hle
      linarith
    have hmN1 : 1 ≤ m N := Nat.one_le_iff_ne_zero.mpr hmN0
    have hC6pos : 0 < C6 := by
      have hmNposR : (0 : ℝ) < ((m N : ℕ) : ℝ) := by
        exact_mod_cast (Nat.pos_of_ne_zero hmN0)
      have hpow : 0 < ((m N : ℕ) : ℝ) ^ 6 := pow_pos hmNposR 6
      by_contra hnot
      have hC6le : C6 ≤ 0 := le_of_not_gt hnot
      have hmul : C6 * ((m N : ℕ) : ℝ) ^ 6 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hC6le (pow_nonneg hmNposR.le 6)
      linarith
    by_cases hCbpos : 0 < Cb
    · -- main case: scale `m N` to `M = K * m N`
      let M : ℕ := K * m N
      have hM1 : 1 ≤ M := by
        have : 0 < M := Nat.mul_pos hK1 (Nat.pos_of_ne_zero hmN0)
        omega
      have hA_M : ∀ b : Fin l, ∀ s ∈ Set.Icc (0 : ℝ) T,
          IsCbOneBound (atest b s) ((M : ℝ) ^ 4) := by
        intro b s hs
        have hsprof : s ∈ profileTimeInterval T :=
          ⟨hs.1, by linarith [hs.2, hbase.hT]⟩
        have hb := (hback b).2.2 s hsprof
        refine m3p_isCbOneBound_mono hb ?_
        have hMcast : (M : ℝ) = (K : ℝ) * ((m N : ℕ) : ℝ) := by
          simp [M]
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
      have hFbound := m3p_integral_bound_of_dominated (γ := γ)
        hbase hframe hN (hS N) ht0 htT hτ0 hτt
        (fun b => (hback b).1) hM1 hA_M hCf0 hfield
        (F := fun Z0 : Config N =>
          if pathVN (S N) f (fun _ => 0) .gaussian t Z0 ≤ γ * Real.log (N : ℝ)
          then
            if (∀ s ∈ Set.Icc (0 : ℝ) τ,
                minSeparationAtLeast ((N : ℝ) ^ (-(3 : ℝ))) (S N s Z0)) then
              ∑ b : Fin l, ∫ s in (0 : ℝ)..τ,
                |pathLossTruncatedTransportField T (S N) Φ (atest b) (m N) s (S N s Z0)|
            else 0
          else 0)
        (by
          intro Z0
          by_cases hH : pathVN (S N) f (fun _ => 0) .gaussian t Z0 ≤ γ * Real.log (N : ℝ)
          · by_cases hsep : ∀ s ∈ Set.Icc (0 : ℝ) τ,
                minSeparationAtLeast ((N : ℝ) ^ (-(3 : ℝ))) (S N s Z0)
            · simp only [if_pos hH, if_pos hsep]
              exact Finset.sum_nonneg fun b _ =>
                intervalIntegral.integral_nonneg hτ0 (fun s _ => abs_nonneg _)
            · simp only [if_pos hH, if_neg hsep]
              exact le_rfl
          · simp only [if_neg hH]
            exact le_rfl)
        (by
          intro Z0
          by_cases hH : pathVN (S N) f (fun _ => 0) .gaussian t Z0 ≤ γ * Real.log (N : ℝ)
          · by_cases hsep : ∀ s ∈ Set.Icc (0 : ℝ) τ,
                minSeparationAtLeast ((N : ℝ) ^ (-(3 : ℝ))) (S N s Z0)
            · simp only [if_pos hH, if_pos hsep]
              -- `pathLossTruncatedTransportField` does not depend on its `m` parameter
              rfl
            · simp only [if_pos hH, if_neg hsep]
              exact Finset.sum_nonneg fun b _ =>
                intervalIntegral.integral_nonneg hτ0 (fun s _ => abs_nonneg _)
          · simp only [if_neg hH]
            exact le_rfl)
      -- compare the real constants
      refine le_trans hFbound ?_
      have hM4eq : (M : ℝ) ^ 4 = (K : ℝ) ^ 4 * ((m N : ℕ) : ℝ) ^ 4 := by
        have hMcast : (M : ℝ) = (K : ℝ) * ((m N : ℕ) : ℝ) := by simp [M]
        rw [hMcast, mul_pow]
      have hlM : (l : ℝ) * (M : ℝ) ^ 4 ≤ max C6 0 * (K : ℝ) ^ 4 * ((m N : ℕ) : ℝ) ^ 10 := by
        have hmN6_nn : 0 ≤ ((m N : ℕ) : ℝ) ^ 6 := pow_nonneg (Nat.cast_nonneg _) 6
        have hmN4_nn : 0 ≤ ((m N : ℕ) : ℝ) ^ 4 := pow_nonneg (Nat.cast_nonneg _) 4
        have hl' : (l : ℝ) ≤ max C6 0 * ((m N : ℕ) : ℝ) ^ 6 := by
          refine le_trans hl ?_
          exact mul_le_mul_of_nonneg_right (le_max_left C6 0) hmN6_nn
        have hstep := mul_le_mul hl' (le_refl ((M : ℝ) ^ 4)) (pow_nonneg (Nat.cast_nonneg _) 4)
          (mul_nonneg (le_max_right C6 0) hmN6_nn)
        rw [hM4eq] at hstep ⊢
        calc (l : ℝ) * ((K : ℝ) ^ 4 * ((m N : ℕ) : ℝ) ^ 4)
            ≤ (max C6 0 * ((m N : ℕ) : ℝ) ^ 6) * ((K : ℝ) ^ 4 * ((m N : ℕ) : ℝ) ^ 4) := hstep
          _ = max C6 0 * (K : ℝ) ^ 4 * ((m N : ℕ) : ℝ) ^ 10 := by ring
      have hbase_le : Cf * (l : ℝ) * (M : ℝ) ^ 4 ≤ Cconst * ((m N : ℕ) : ℝ) ^ 10 := by
        dsimp [Cconst]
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
      calc Cf * (l : ℝ) * (M : ℝ) ^ 4 * t *
            (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
            (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)
          = (Cf * (l : ℝ) * (M : ℝ) ^ 4) *
              (t * (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
                (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)) := by ring
        _ ≤ (Cconst * ((m N : ℕ) : ℝ) ^ 10) *
              (t * (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
                (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)) :=
              mul_le_mul_of_nonneg_right hbase_le hweights_nn
        _ = Cconst * t * ((m N : ℕ) : ℝ) ^ 10 *
              (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
              (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) := by ring
    · -- non-positive `Cb`
      by_cases hCb0 : Cb = 0
      · -- zero test family
        have hzero_test : ∀ b : Fin l, ∀ t' ∈ profileTimeInterval T,
            ∀ z : Phase, atest b t' z = 0 := by
          intro b t' ht' z
          have hb := (hback b).2.2 t' ht'
          have hb0 : IsCbOneBound (atest b t') 0 := by
            have hzero : Cb * ((m N : ℕ) : ℝ) ^ 4 = 0 := by simp [hCb0]
            rwa [hzero] at hb
          exact m3p_isCbOneBound_eq_zero hb0 z
        have hzero : ∀ Z0 : Config N,
            (if pathVN (S N) f (fun _ => 0) .gaussian t Z0 ≤ γ * Real.log (N : ℝ)
              then
                if (∀ s ∈ Set.Icc (0 : ℝ) τ,
                    minSeparationAtLeast ((N : ℝ) ^ (-(3 : ℝ))) (S N s Z0)) then
                  ∑ b : Fin l, ∫ s in (0 : ℝ)..τ,
                    |pathLossTruncatedTransportField T (S N) Φ (atest b) (m N) s (S N s Z0)|
                else 0
              else 0) = 0 := by
          intro Z0
          by_cases hH : pathVN (S N) f (fun _ => 0) .gaussian t Z0 ≤ γ * Real.log (N : ℝ)
          · by_cases hsep : ∀ s ∈ Set.Icc (0 : ℝ) τ,
                minSeparationAtLeast ((N : ℝ) ^ (-(3 : ℝ))) (S N s Z0)
            · simp only [if_pos hH, if_pos hsep]
              have hsum0 : (∑ b : Fin l, ∫ s in (0 : ℝ)..τ,
                  |pathLossTruncatedTransportField T (S N) Φ (atest b) (m N) s (S N s Z0)|) = 0 := by
                refine Finset.sum_eq_zero fun b _ => ?_
                have hcongr : (∫ s in (0 : ℝ)..τ,
                    |pathLossTruncatedTransportField T (S N) Φ (atest b) (m N) s (S N s Z0)|)
                    = ∫ s in (0 : ℝ)..τ, (0 : ℝ) := by
                  refine intervalIntegral.integral_congr fun s hs => ?_
                  rw [Set.uIcc_of_le hτ0] at hs
                  have hsprof : s ∈ profileTimeInterval T :=
                    ⟨hs.1, by linarith [hs.2, hτT, hbase.hT]⟩
                  rw [m3p_pathLossTruncatedTransportField_eq_zero_of_zero_test
                    (hzero_test b) (m N) hsprof (S N s Z0), abs_zero]
                rw [hcongr]
                simp
              exact hsum0
            · simp only [if_pos hH, if_neg hsep]
          · simp only [if_neg hH]
        exact m3p_integral_le_of_pointwise_zero hzero hRHS_nn
      · -- `Cb < 0` is impossible
        exfalso
        have hCbneg : Cb < 0 := lt_of_le_of_ne (le_of_not_gt hCbpos) hCb0
        let b0 : Fin l := ⟨0, Nat.pos_of_ne_zero hl0⟩
        have hb0 := (hback b0).2.2 (0 : ℝ) (m3_mem_profile_zero hbase)
        have hle : 0 ≤ Cb * ((m N : ℕ) : ℝ) ^ 4 := hb0.1
        have hmNposR : (0 : ℝ) < ((m N : ℕ) : ℝ) := by
          exact_mod_cast (Nat.pos_of_ne_zero hmN0)
        have hpow : 0 < ((m N : ℕ) : ℝ) ^ 4 := pow_pos hmNposR 4
        have hneg : Cb * ((m N : ℕ) : ℝ) ^ 4 < 0 := mul_neg_of_neg_of_pos hCbneg hpow
        linarith


theorem gaussianPathwiseComparisonGoodSetBound_of_profile
    [IsFiniteMeasure (vlasovMeasure f 0)]
    (hbase : PathLossProfile T f) {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame 2 T f Φ)
    (m : ℕ → ℕ) (C3 γ Cb C6 : ℝ) :
    GaussianPathwiseComparisonGoodSetBound (T := T) (f := f)
      Φ m C3 γ Cb C6 := by
  classical
  obtain ⟨Cf, hCf0, hCf⟩ := pathLoss_eq_field_truncated_p32_closed hbase hframe 1 one_pos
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
  let Cconst : ℝ := Cf * (K : ℝ) ^ 4 * max C6 0
  have hCconst0 : 0 ≤ Cconst := by
    dsimp [Cconst]
    have h1 : 0 ≤ (K : ℝ) ^ 4 := pow_nonneg (Nat.cast_nonneg K) 4
    have h2 : 0 ≤ max C6 0 := le_max_right _ _
    positivity
  refine ⟨Cconst, hCconst0, ?_⟩
  intro S hS N hN t ht0 htT τ hτhalf hτt l F atest hback hl
  have hτ0 : 0 ≤ τ := le_trans (by linarith : 0 ≤ t / 2) hτhalf
  have hτT : τ ≤ T := le_trans hτt htT
  let μ0 := initialProductLaw (f 0) N
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := by
    refine Real.log_nonneg ?_
    exact_mod_cast (show 1 ≤ N by omega)
  have hRHS_nn : 0 ≤ Cconst * t * ((m N : ℕ) : ℝ) ^ 10 *
      (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
      (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) := by
    have h1 : 0 ≤ (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) :=
      Real.rpow_nonneg hNpos.le _
    have h2 : 0 ≤ (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) :=
      Real.rpow_nonneg hlogN_nn _
    have h3 : 0 ≤ ((m N : ℕ) : ℝ) ^ 10 := pow_nonneg (Nat.cast_nonneg _) 10
    positivity
  by_cases hl0 : l = 0
  · subst hl0
    have hzero : ∀ Z0 : Config N,
        (if pathVN (S N) f (fun _ => 0) .gaussian t Z0 ≤ γ * Real.log (N : ℝ)
          then
            if (∀ s ∈ Set.Icc (0 : ℝ) τ,
                minSeparationAtLeast ((N : ℝ) ^ (-(3 : ℝ))) (S N s Z0)) then
              ∑ b : Fin 0,
                |gaussPLVectorX Φ τ (F.φ) (S N τ Z0) b -
                  empiricalField (fun z : Phase => atest b 0 z) Z0|
            else 0
          else 0) = 0 := by
      intro Z0
      by_cases hH : pathVN (S N) f (fun _ => 0) .gaussian t Z0 ≤ γ * Real.log (N : ℝ)
      · simp [hH]
      · simp [hH]
    exact m3p_integral_le_of_pointwise_zero hzero hRHS_nn
  · have hlpos : 0 < (l : ℝ) := by
      have : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr hl0
      exact_mod_cast this
    have hmN0 : m N ≠ 0 := by
      intro h0
      have hle : (l : ℝ) ≤ C6 * ((0 : ℕ) : ℝ) ^ 6 := by
        simpa [h0] using hl
      have : (l : ℝ) ≤ 0 := by simpa using hle
      linarith
    have hmN1 : 1 ≤ m N := Nat.one_le_iff_ne_zero.mpr hmN0
    have hC6pos : 0 < C6 := by
      have hmNposR : (0 : ℝ) < ((m N : ℕ) : ℝ) := by
        exact_mod_cast (Nat.pos_of_ne_zero hmN0)
      have hpow : 0 < ((m N : ℕ) : ℝ) ^ 6 := pow_pos hmNposR 6
      by_contra hnot
      have hC6le : C6 ≤ 0 := le_of_not_gt hnot
      have hmul : C6 * ((m N : ℕ) : ℝ) ^ 6 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hC6le (pow_nonneg hmNposR.le 6)
      linarith
    by_cases hCbpos : 0 < Cb
    · let M : ℕ := K * m N
      have hM1 : 1 ≤ M := by
        have : 0 < M := Nat.mul_pos hK1 (Nat.pos_of_ne_zero hmN0)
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
      have hFbound := m3p_integral_bound_of_dominated (γ := γ)
        hbase hframe hN (hS N) ht0 htT hτ0 hτt
        (fun b => (hback b).1) hM1 hA_M hCf0 hfield
        (F := fun Z0 : Config N =>
          if pathVN (S N) f (fun _ => 0) .gaussian t Z0 ≤ γ * Real.log (N : ℝ)
          then
            if (∀ s ∈ Set.Icc (0 : ℝ) τ,
                minSeparationAtLeast ((N : ℝ) ^ (-(3 : ℝ))) (S N s Z0)) then
              ∑ b : Fin l,
                |gaussPLVectorX Φ τ (F.φ) (S N τ Z0) b -
                  empiricalField (fun z : Phase => atest b 0 z) Z0|
            else 0
          else 0)
        (by
          intro Z0
          by_cases hH : pathVN (S N) f (fun _ => 0) .gaussian t Z0 ≤ γ * Real.log (N : ℝ)
          · by_cases hsep : ∀ s ∈ Set.Icc (0 : ℝ) τ,
                minSeparationAtLeast ((N : ℝ) ^ (-(3 : ℝ))) (S N s Z0)
            · simp only [if_pos hH, if_pos hsep]
              exact Finset.sum_nonneg fun b _ => abs_nonneg _
            · simp only [if_pos hH, if_neg hsep]
              exact le_rfl
          · simp only [if_neg hH]
            exact le_rfl)
        (by
          intro Z0
          by_cases hH : pathVN (S N) f (fun _ => 0) .gaussian t Z0 ≤ γ * Real.log (N : ℝ)
          · by_cases hsep : ∀ s ∈ Set.Icc (0 : ℝ) τ,
                minSeparationAtLeast ((N : ℝ) ^ (-(3 : ℝ))) (S N s Z0)
            · simp only [if_pos hH, if_pos hsep]
              refine Finset.sum_le_sum fun b _ => ?_
              have hfree := m3p_isCollisionFree_of_sep (hS N) hτ0 hsep
              have hpt := m3_pathwise_pointwise_good (hbase := hbase) (hframe := hframe)
                hN (hS N) hτ0 hτT hfree (hback b).1
                (fun s hs => (hback b).2.2 s
                  ⟨hs.1, by linarith [hs.2, hτT, hbase.hT]⟩) hsep (m := m N)
              have hX := m3_gaussPLVectorX_eq_pathLossFieldObservable (Φ := Φ)
                (l := l) (τ := τ) (φ := F.φ) (a := atest b) (Z := S N τ Z0) (b := b)
                (hback b).2.1
              rw [hX]
              have hMcongr : (∫ s in (0 : ℝ)..τ,
                  |pathLossTruncatedTransportField T (S N) Φ (atest b) M s (S N s Z0)|)
                  = ∫ s in (0 : ℝ)..τ,
                  |pathLossTruncatedTransportField T (S N) Φ (atest b) (m N) s (S N s Z0)| := rfl
              rw [hMcongr]
              exact hpt
            · simp only [if_pos hH, if_neg hsep]
              exact Finset.sum_nonneg fun b _ =>
                intervalIntegral.integral_nonneg hτ0 (fun s _ => abs_nonneg _)
          · simp only [if_neg hH]
            exact le_rfl)
      refine le_trans hFbound ?_
      have hM4eq : (M : ℝ) ^ 4 = (K : ℝ) ^ 4 * ((m N : ℕ) : ℝ) ^ 4 := by
        have hMcast : (M : ℝ) = (K : ℝ) * ((m N : ℕ) : ℝ) := by simp [M]
        rw [hMcast, mul_pow]
      have hlM : (l : ℝ) * (M : ℝ) ^ 4 ≤ max C6 0 * (K : ℝ) ^ 4 * ((m N : ℕ) : ℝ) ^ 10 := by
        have hmN6_nn : 0 ≤ ((m N : ℕ) : ℝ) ^ 6 := pow_nonneg (Nat.cast_nonneg _) 6
        have hmN4_nn : 0 ≤ ((m N : ℕ) : ℝ) ^ 4 := pow_nonneg (Nat.cast_nonneg _) 4
        have hl' : (l : ℝ) ≤ max C6 0 * ((m N : ℕ) : ℝ) ^ 6 := by
          refine le_trans hl ?_
          exact mul_le_mul_of_nonneg_right (le_max_left C6 0) hmN6_nn
        have hstep := mul_le_mul hl' (le_refl ((M : ℝ) ^ 4)) (pow_nonneg (Nat.cast_nonneg _) 4)
          (mul_nonneg (le_max_right C6 0) hmN6_nn)
        rw [hM4eq] at hstep ⊢
        calc (l : ℝ) * ((K : ℝ) ^ 4 * ((m N : ℕ) : ℝ) ^ 4)
            ≤ (max C6 0 * ((m N : ℕ) : ℝ) ^ 6) * ((K : ℝ) ^ 4 * ((m N : ℕ) : ℝ) ^ 4) := hstep
          _ = max C6 0 * (K : ℝ) ^ 4 * ((m N : ℕ) : ℝ) ^ 10 := by ring
      have hbase_le : Cf * (l : ℝ) * (M : ℝ) ^ 4 ≤ Cconst * ((m N : ℕ) : ℝ) ^ 10 := by
        dsimp [Cconst]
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
      calc Cf * (l : ℝ) * (M : ℝ) ^ 4 * t *
            (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
            (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)
          = (Cf * (l : ℝ) * (M : ℝ) ^ 4) *
              (t * (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
                (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)) := by ring
        _ ≤ (Cconst * ((m N : ℕ) : ℝ) ^ 10) *
              (t * (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
                (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)) :=
              mul_le_mul_of_nonneg_right hbase_le hweights_nn
        _ = Cconst * t * ((m N : ℕ) : ℝ) ^ 10 *
              (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
              (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) := by ring
    · by_cases hCb0 : Cb = 0
      · -- zero test family: all vectors vanish
        have hzero_test : ∀ b : Fin l, ∀ t' ∈ profileTimeInterval T,
            ∀ z : Phase, atest b t' z = 0 := by
          intro b t' ht' z
          have hb := (hback b).2.2 t' ht'
          have hb0 : IsCbOneBound (atest b t') 0 := by
            have hzero : Cb * ((m N : ℕ) : ℝ) ^ 4 = 0 := by simp [hCb0]
            rwa [hzero] at hb
          exact m3p_isCbOneBound_eq_zero hb0 z
        have hτprof : τ ∈ profileTimeInterval T :=
          ⟨hτ0, by linarith [hτT, hbase.hT]⟩
        have hzero : ∀ Z0 : Config N,
            (if pathVN (S N) f (fun _ => 0) .gaussian t Z0 ≤ γ * Real.log (N : ℝ)
              then
                if (∀ s ∈ Set.Icc (0 : ℝ) τ,
                    minSeparationAtLeast ((N : ℝ) ^ (-(3 : ℝ))) (S N s Z0)) then
                  ∑ b : Fin l,
                    |gaussPLVectorX Φ τ (F.φ) (S N τ Z0) b -
                      empiricalField (fun z : Phase => atest b 0 z) Z0|
                else 0
              else 0) = 0 := by
          intro Z0
          have hsum0 : (∑ b : Fin l,
              |gaussPLVectorX Φ τ (F.φ) (S N τ Z0) b -
                empiricalField (fun z : Phase => atest b 0 z) Z0|) = 0 := by
            refine Finset.sum_eq_zero fun b _ => ?_
            have hX0 : gaussPLVectorX Φ τ (F.φ) (S N τ Z0) b = 0 := by
              have hX := m3_gaussPLVectorX_eq_pathLossFieldObservable (Φ := Φ)
                (l := l) (τ := τ) (φ := F.φ) (a := atest b) (Z := S N τ Z0) (b := b)
                (hback b).2.1
              rw [hX]
              exact m3p_pathLossFieldObservable_eq_zero_of_zero_test (hzero_test b)
                hτprof (S N τ Z0)
            have hY0 : empiricalField (fun z : Phase => atest b 0 z) Z0 = 0 := by
              unfold empiricalField
              have hsum : (∑ i : Fin N, atest b 0 (Z0 i)) = 0 := by
                refine Finset.sum_eq_zero fun i _ => ?_
                exact hzero_test b 0 (m3_mem_profile_zero hbase) (Z0 i)
              rw [hsum, mul_zero]
            rw [hX0, hY0, sub_self, abs_zero]
          by_cases hH : pathVN (S N) f (fun _ => 0) .gaussian t Z0 ≤ γ * Real.log (N : ℝ)
          · by_cases hsep : ∀ s ∈ Set.Icc (0 : ℝ) τ,
                minSeparationAtLeast ((N : ℝ) ^ (-(3 : ℝ))) (S N s Z0)
            · simp only [if_pos hH, if_pos hsep, hsum0]
            · simp only [if_pos hH, if_neg hsep]
          · simp only [if_neg hH]
        exact m3p_integral_le_of_pointwise_zero hzero hRHS_nn
      · exfalso
        have hCbneg : Cb < 0 := lt_of_le_of_ne (le_of_not_gt hCbpos) hCb0
        let b0 : Fin l := ⟨0, Nat.pos_of_ne_zero hl0⟩
        have hb0 := (hback b0).2.2 (0 : ℝ) (m3_mem_profile_zero hbase)
        have hle : 0 ≤ Cb * ((m N : ℕ) : ℝ) ^ 4 := hb0.1
        have hmNposR : (0 : ℝ) < ((m N : ℕ) : ℝ) := by
          exact_mod_cast (Nat.pos_of_ne_zero hmN0)
        have hpow : 0 < ((m N : ℕ) : ℝ) ^ 4 := pow_pos hmNposR 4
        have hneg : Cb * ((m N : ℕ) : ℝ) ^ 4 < 0 := mul_neg_of_neg_of_pos hCbneg hpow
        linarith



end RieszChaos.ProofsB
