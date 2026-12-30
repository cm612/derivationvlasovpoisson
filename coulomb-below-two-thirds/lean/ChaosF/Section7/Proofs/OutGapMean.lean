module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.SignedTubeMass
public import ChaosF.Section7.OuterDefs
public import ChaosF.Section4.Proofs.RatioGeometry
public import ChaosF.Section4.Proofs.RatioVelocity
public import ChaosF.Section6.Proofs.PairCapScales

/-! Conditional probability for a weak visit at the outer gap scale. -/

@[expose] public section

namespace ChaosF.Proofs

open Set S7 MeasureTheory
open scoped ENNReal

theorem out_gap_mean (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T →
      ∀ N ≥ N₀, 2 ≤ N → ∀ I : Step N, I.h = sch1 N → I.d = scd1 N → I.InTime T →
        ∀ b z y, scrr N ≤ y → y ^ 2 ≤ 4 * scZ0 N * I.h →
          ∃ G : Set Phase, MeasurableSet G ∧
            (RepulsiveChaos.markLaw E.f (I.from' b) G).toReal ≤ C * I.h * y ^ 2 * (scZ0 N / y) ^ 4 ∧
            ∀ w, I.pr E b z w ≤ 2 * y → ‖z.2 - w.2‖ ≤ 2 * scZ0 N / y → w ∈ G := by
  by_cases hpad : 0 < pad
  swap
  · exact ⟨1, one_pos, 0, fun E hE => (hpad hE.data.pad_pos).elim⟩
  by_cases hCf : 0 < Cf
  swap
  · exact ⟨1, one_pos, 0, fun E hE => (hCf hE.data.C_pos).elim⟩
  let K := coarseMassK Cf cf + Cf * RepulsiveChaos.spatialBallConstant ^ 2
  have hK : 0 ≤ K := add_nonneg (coarseMassK_nonneg Cf cf hCf.le) (by positivity)
  let A := max 1 Cf
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨N₀, hsmall⟩ := cap_small_power (219583 * eta) (min (pad / 2) (1 / (16 * A)))
    (by norm_num [eta]) (lt_min (by positivity) (by positivity))
  refine ⟨216 * 4 * 8 ^ 4 * (K + 1), by positivity, N₀, ?_⟩
  intro E hE hET N hN₀ hN I hh _ ht b z y hy hyh
  have htE : I.InTime E.T := hET.symm ▸ ht
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hh₀ : 0 < I.h := by rw [hh]; exact Real.rpow_pos_of_pos hn _
  have hhsmall : I.h ≤ min (pad / 2) (1 / (16 * A)) := by
    rw [hh]
    simpa only [sch1, powScale, Int.cast_neg, Int.cast_ofNat, neg_mul] using hsmall N hN₀
  have hhp : I.h ≤ pad / 2 := hhsmall.trans (min_le_left _ _)
  have hhA : I.h ≤ 1 / (16 * A) := hhsmall.trans (min_le_right _ _)
  have hAh : 16 * A * I.h ≤ 1 := by
    have hp := (le_div_iff₀ (show 0 < 16 * A by positivity)).mp hhA
    nlinarith only [hp]
  have hh₁ : I.h ≤ 1 / 2 := by
    have hb := mul_le_mul_of_nonneg_right (show 1 ≤ A from le_max_left _ _) hh₀.le
    nlinarith only [hAh, hb]
  have hCf₁ : Cf * I.h ≤ 1 / 16 := by
    have hb := mul_le_mul_of_nonneg_right (show Cf ≤ A from le_max_right _ _) hh₀.le
    linarith
  have hCf₂ : Cf * I.h ^ 2 ≤ 1 / 16 := by
    have hl := mul_le_mul_of_nonneg_left (show I.h ≤ 1 by linarith) (mul_nonneg hCf.le hh₀.le)
    nlinarith only [hl, hCf₁]
  let s := I.from' b
  let t₁ := I.a + I.h
  let J := Icc I.a t₁
  have hJsub : Icc I.a I.b ⊆ J := Icc_subset_Icc le_rfl (by dsimp [t₁]; linarith [ht.length])
  have hwin (t : ℝ) (ht' : t ∈ J) : t ∈ paddedWindow E.T pad := by
    change -pad < t ∧ t < E.T + pad
    have ht'' : t ≤ I.a + I.h := ht'.2
    exact ⟨by linarith [ht'.1, ht.start], by linarith [ht'', ht.order, htE.stop]⟩
  have hsJ : s ∈ J := hJsub (miss_from_mem htE b)
  have hs := hwin s hsJ
  have hlen : t₁ - I.a = I.h := by dsimp [t₁]; ring
  have hr : 0 < scrr N := by unfold scrr dPlus sch1 scLam powScale; positivity
  have hy₀ : 0 < y := hr.trans_le hy
  have hz₀ : 0 < scZ0 N := by unfold scZ0 charge sch1 powScale; positivity
  let v := scZ0 N / y
  have hv₀ : 0 < v := div_pos hz₀ hy₀
  have hyv : y ≤ 4 * v * I.h := by
    calc
      y ≤ (4 * scZ0 N * I.h) / y :=
        (le_div_iff₀ hy₀).mpr (by simpa only [pow_two] using hyh)
      _ = _ := by dsimp [v]; ring
  let μ := RepulsiveChaos.markLaw E.f s
  have : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData s hs).1
  let Bad : Set Phase := {w | ∃ t ∈ J,
    ‖(E.φ t s z).1 - (E.φ t s w).1‖ ≤ 2 * y ∧ ‖(E.φ t s z).2 - (E.φ t s w).2‖ ≤ 8 * v}
  have hmass := signed_tube_mass hE.data hE.flow hs hwin
    (by rw [hlen]; linarith : Cf * (t₁ - I.a)^2 ≤ 1 / 4)
    (by positivity : 0 < 2 * y) (by positivity : 0 < 8 * v)
    (by rw [hlen]; nlinarith only [hyv] : 2 * y ≤ (t₁ - I.a) * (8 * v))
    μ 1 zero_le_one (by simp [μ]) z
  change μ Bad ≤ _ at hmass
  refine ⟨toMeasurable μ Bad, measurableSet_toMeasurable μ Bad, ?_, ?_⟩
  · change (μ (toMeasurable μ Bad)).toReal ≤ _
    rw [measure_toMeasurable]
    rw [hlen] at hmass
    have hnmin : 0 ≤ min 1 ((8*v)^3) := le_min (by norm_num) (by positivity)
    have hnn : 0 ≤ 216 * 1 * K * (I.h * (2*y)^2 * (8*v) * min 1 ((8*v)^3)) := by positivity
    refine (ENNReal.toReal_le_of_le_ofReal hnn hmass).trans ?_
    have hnon : 0 ≤ 216 * 1 * K * (I.h * (2*y)^2 * (8*v)) := by positivity
    calc
      _ = (216 * 1 * K * (I.h * (2*y)^2 * (8*v))) * min 1 ((8*v)^3) := by ring
      _ ≤ (216 * 1 * K * (I.h * (2*y)^2 * (8*v))) * (8*v)^3 :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hnon
      _ = (216 * 4 * 8 ^ 4 * K) * (I.h * y^2 * v^4) := by ring
      _ ≤ (216 * 4 * 8 ^ 4 * (K+1)) * (I.h * y^2 * v^4) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by dsimp [v]; ring
  · intro w hpr hw
    apply subset_toMeasurable μ Bad
    obtain ⟨t, ht', htmin⟩ := (ratio_price_min I E hE htE hN b z w).2.2.2
    have hx : ‖(E.φ t s z).1 - (E.φ t s w).1‖ ≤ 2 * y :=
      (le_max_right _ _).trans (htmin.symm ▸ hpr)
    let X (u : ℝ) := (E.φ u s z).1 - (E.φ u s w).1
    let V (u : ℝ) := (E.φ u s z).2 - (E.φ u s w).2
    let F (u : ℝ) := ChaosF.E E.f u (E.φ u s z).1 - ChaosF.E E.f u (E.φ u s w).1
    have hX (u : ℝ) (hu : u ∈ J) : HasDerivAt X (V u) u :=
      ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt u
        (hE.flow.deriv s hs u (hwin u hu) z)).sub
        ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt u
          (hE.flow.deriv s hs u (hwin u hu) w))
    have hV (u : ℝ) (hu : u ∈ J) : HasDerivAt V (F u) u :=
      ((ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt u
        (hE.flow.deriv s hs u (hwin u hu) z)).sub
        ((ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt u
          (hE.flow.deriv s hs u (hwin u hu) w))
    have hF (u : ℝ) (hu : u ∈ J) : ‖F u‖ ≤ Cf * ‖X u‖ :=
      sp_E_lip E.T pad Cf cf E.f hE.data u (hwin u hu) _ _
    have hVs : ‖V s‖ ≤ 2 * v := by
      dsimp [V]; rw [hE.flow.self s hs z, hE.flow.self s hs w]
      simpa only [v, mul_div_assoc] using hw
    have hrv : 2 * y ≤ 4 * v := by
      have h := mul_le_mul_of_nonneg_left hh₁ (show 0 ≤ 4 * v by positivity)
      nlinarith only [hyv, h]
    have hdiff := ratio_velocity_stability Cf (2*y) (4*v) hsJ (hJsub ht') hCf.le
      (by rwa [hlen]) (by rwa [hlen]) (by positivity) (by positivity) hrv
      hX hV hF hx (hVs.trans (by linarith [hv₀])) t (hJsub ht')
    have hv' := norm_sub_le (V t - V s) (-V s)
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at hv'
    exact ⟨t, hJsub ht', hx, hv'.trans (by linarith)⟩

end ChaosF.Proofs
