module

public import VPFPChaos.Tracking.X2.DynkinSignedPrimitive
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# X2: shifted positive Dynkin identity on an interval

For a signed bounded rate `c` with nonnegative shift `Cc` and cumulative `A`, the
rate `d = c + Cc` is nonnegative and `dynkin_killed` applies with cumulative
`A' = A + Cc t`.  Fubini over the time interval yields the difference identity
for the shifted exponential weight; the mean value and integrand bounds needed
later are exported together with it.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open VPFPChaos.Dynkin CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set Classical
open scoped NNReal ENNReal

/-- Shifted killed Dynkin identity with `d = c + Cc` and `A' = A + Cc t`, together
with the bounds and measurability used by the integrating-factor step. -/
theorem trkX2_shifted_dynkin_interval
    {U : Type*} [MeasurableSpace U] {k N : ℕ} {hk : k ≤ N} {σ : ℝ}
    {ν : Measure U} [IsProbabilityMeasure ν] {W : Measure C(ℝ≥0, Pos)}
    (hW : IsWienerMeasure W)
    {Z : ℝ≥0 → Samp U N → Fin k → Phase} {b : ℝ≥0 → Samp U N → Fin k → Pos}
    {C M K : ℝ} (hS : StoppedSys hk σ ν W (fun _ : Samp U N => ⊤) Z b C M)
    (hσ : 0 ≤ σ) {ψ : (Fin k → Phase) → ℝ} (hψ : IsC3b ψ K)
    {c : ℝ≥0 → Samp U N → ℝ} {Cc : ℝ}
    (hCc : 0 ≤ Cc) (hcm : Measurable fun q : ℝ≥0 × Samp U N => c q.1 q.2)
    (hcb : ∀ u p, |c u p| ≤ Cc)
    {A : ℝ≥0 → Samp U N → ℝ}
    (hAdef : ∀ p t, A t p = ∫ u in (0 : ℝ)..(t : ℝ), c u.toNNReal p)
    (hAad : ∀ t, Measurable[VPFPChaos.Dynkin.filt (U := U) (N := N) t] (A t))
    {s t : ℝ≥0} (hst : s ≤ t)
    {G : Samp U N → ℝ} (hG : Measurable[VPFPChaos.Dynkin.filt (U := U) (N := N) s] G)
    {B : ℝ} (hB : ∀ p, |G p| ≤ B) :
    (∀ (p : Samp U N) (r : ℝ≥0),
      |genK σ ψ (Z r p) (b r p)| ≤ (k : ℝ) * K * (M + C + 3 * |σ|)) ∧
    (∀ (p : Samp U N) (r : ℝ≥0), |A r p| ≤ Cc * (r : ℝ)) ∧
    (∀ p : Samp U N, Continuous fun r : ℝ≥0 => A r p) ∧
    Measurable (fun u : ℝ => ∫ p, trkX2_shiftedJ σ ψ Z b c Cc A G u p ∂(Pr (N := N) ν W)) ∧
    (∀ u ∈ Set.uIoc (s : ℝ) (t : ℝ), ∀ p : Samp U N,
      ‖trkX2_shiftedJ σ ψ Z b c Cc A G u p‖ ≤ trkX2_shiftedNormBound B k K M C σ Cc (t : ℝ)) ∧
    (∀ (r : ℝ≥0), s ≤ r → r ≤ t →
      (∫ p, G p * (Real.exp (-(A r p + Cc * (r : ℝ))) * ψ (Z r p))
          ∂(Pr (N := N) ν W))
        - ∫ p, G p * (Real.exp (-(A s p + Cc * (s : ℝ))) * ψ (Z s p))
          ∂(Pr (N := N) ν W)
      = ∫ u in (s : ℝ)..(r : ℝ),
          ∫ p, trkX2_shiftedJ σ ψ Z b c Cc A G u p ∂(Pr (N := N) ν W)) := by
  haveI := hW.isProbabilityMeasure
  haveI : IsProbabilityMeasure (Pr (N := N) ν W) := inferInstance
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hψ.bound0 0)
  -- Shifted nonnegative rate `d = c + Cc` and cumulative `A' = A + Cc * t`.
  let d : ℝ≥0 → Samp U N → ℝ := fun u p => c u p + Cc
  let A' : ℝ≥0 → Samp U N → ℝ := fun r p => A r p + Cc * (r : ℝ)
  have hAcont : ∀ p : Samp U N, Continuous fun r : ℝ≥0 => A r p := by
    intro p
    have hint : ∀ a b : ℝ, IntervalIntegrable (fun u : ℝ => c u.toNNReal p) volume a b :=
      fun a b => trkX2_shifted_intervalIntegrable_bound hcm hcb p a b
    have hprim := intervalIntegral.continuous_primitive hint 0
    have e : (fun r : ℝ≥0 => A r p) =
        (fun x : ℝ => ∫ u in (0 : ℝ)..x, c u.toNNReal p) ∘ (fun r : ℝ≥0 => (r : ℝ)) := by
      funext r
      rw [hAdef p r]
      rfl
    rw [e]
    exact hprim.comp NNReal.continuous_coe
  have hkill : KillRate (fun _ : Samp U N => ⊤) d (2 * Cc) A' := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro u p
      have := neg_abs_le (c u p)
      dsimp [d]
      linarith [hcb u p]
    · intro u p
      have h1 : c u p ≤ |c u p| := le_abs_self _
      have h2 := hcb u p
      dsimp [d]
      linarith
    · exact hcm.add measurable_const
    · intro p r
      dsimp [A', d]
      rw [hAdef p r]
      have hint_c : IntervalIntegrable (fun u : ℝ => c u.toNNReal p) volume
          (0 : ℝ) (r : ℝ) := trkX2_shifted_intervalIntegrable_bound hcm hcb p 0 (r : ℝ)
      have hcongr : (∫ u in (0 : ℝ)..(r : ℝ),
            (if live (⊤ : ℝ≥0∞) u then d u.toNNReal p else 0))
          = ∫ u in (0 : ℝ)..(r : ℝ), (c u.toNNReal p + Cc) := by
        refine intervalIntegral.integral_congr fun u _ => ?_
        rw [if_pos (show live (⊤ : ℝ≥0∞) u from ENNReal.coe_lt_top)]
      rw [hcongr, intervalIntegral.integral_add hint_c intervalIntegrable_const,
        intervalIntegral.integral_const]
      simp only [sub_zero, smul_eq_mul]
      ring
    · intro r
      dsimp [A']
      exact (hAad r).add measurable_const
  -- Positive killed Dynkin formula with rate `d`.
  have hpos := dynkin_killed (ν := ν) hW hS hσ hkill hψ hst hG hB
  -- Joint measurability of the shifted integrand.
  let Jd : ℝ → Samp U N → ℝ := fun u p =>
    G p * (Real.exp (-A' u.toNNReal p) *
      (genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)
        - d u.toNNReal p * ψ (Z u.toNNReal p)))
  have hGamb : Measurable G := hG.mono (VPFPChaos.Dynkin.filt_le s) le_rfl
  have hjointGen : Measurable fun q : ℝ × Samp U N =>
      genK σ ψ (Z q.1.toNNReal q.2) (b q.1.toNNReal q.2) :=
    measurable_jointGen hS hψ
  have hjointZ : Measurable fun q : ℝ × Samp U N => Z q.1.toNNReal q.2 :=
    measurable_jointZ hS
  have hψcont : Continuous ψ := hψ.contDiff.continuous
  have hjointψ : Measurable fun q : ℝ × Samp U N => ψ (Z q.1.toNNReal q.2) :=
    hψcont.measurable.comp hjointZ
  have hjointA' : Measurable fun q : ℝ × Samp U N => A' q.1.toNNReal q.2 :=
    measurable_jointA hkill
  have hjointc : Measurable fun q : ℝ × Samp U N => c q.1.toNNReal q.2 := by
    have hpair : Measurable fun q : ℝ × Samp U N => (q.1.toNNReal, q.2) :=
      (measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd
    exact hcm.comp hpair
  have hjointd : Measurable fun q : ℝ × Samp U N => d q.1.toNNReal q.2 :=
    hjointc.add measurable_const
  have hJmeas : Measurable fun q : ℝ × Samp U N => Jd q.1 q.2 := by
    unfold Jd
    exact (hGamb.comp measurable_snd).mul
      ((Real.measurable_exp.comp hjointA'.neg).mul
        (hjointGen.sub (hjointd.mul hjointψ)))
  have hgenBd : ∀ (p : Samp U N) (r : ℝ≥0),
      |genK σ ψ (Z r p) (b r p)|
        ≤ (k : ℝ) * K * (M + C + 3 * |σ|) := by
    intro p r
    exact abs_genK_le hψ σ _ _ (fun i => hS.v_bdd p r i
      (by simp : ((r : ℝ≥0∞) < (⊤ : ℝ≥0∞)))) (fun i => hS.b_bdd p r i
      (by simp : ((r : ℝ≥0∞) < (⊤ : ℝ≥0∞))))
  -- Bound on the cumulative signed rate along each path.
  have hAbound : ∀ (p : Samp U N) (r : ℝ≥0), |A r p| ≤ Cc * (r : ℝ) := by
    intro p r
    rw [hAdef p r]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := (r : ℝ)) (C := Cc)
      (f := fun u : ℝ => c u.toNNReal p)
      (fun u _ => by
        rw [Real.norm_eq_abs]
        exact hcb u.toNNReal p)
    rw [Real.norm_eq_abs] at h
    simpa [abs_of_nonneg r.2, sub_zero] using h
  have hExpBound : ∀ (p : Samp U N) (r : ℝ≥0), r ≤ t →
      |Real.exp (-A' r p)| ≤ Real.exp (2 * Cc * (t : ℝ)) := by
    intro p r hr
    dsimp [A']
    have h1 : |A r p| ≤ Cc * (r : ℝ) := hAbound p r
    have h2 : |Cc * (r : ℝ)| = Cc * (r : ℝ) := by
      exact abs_of_nonneg (mul_nonneg hCc (NNReal.coe_nonneg r))
    have habs : |A r p + Cc * (r : ℝ)| ≤ 2 * Cc * (t : ℝ) := by
      calc |A r p + Cc * (r : ℝ)| ≤ |A r p| + |Cc * (r : ℝ)| := abs_add_le _ _
        _ ≤ Cc * (r : ℝ) + Cc * (r : ℝ) := by linarith
        _ = 2 * Cc * (r : ℝ) := by ring
        _ ≤ 2 * Cc * (t : ℝ) := by
            have hc2 : 0 ≤ 2 * Cc := by positivity
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast hr) hc2
    calc |Real.exp (-(A r p + Cc * (r : ℝ)))|
        = Real.exp (-(A r p + Cc * (r : ℝ))) := abs_of_pos (Real.exp_pos _)
      _ ≤ Real.exp |A r p + Cc * (r : ℝ)| := Real.exp_le_exp.mpr (neg_le_abs _)
      _ ≤ Real.exp (2 * Cc * (t : ℝ)) := Real.exp_le_exp.mpr habs
  let R : ℝ := Real.exp (2 * Cc * (t : ℝ)) *
    (max B 0 * ((k : ℝ) * K * (M + C + 3 * |σ|) + 2 * Cc * K))
  have hRbound : ∀ u ∈ Set.uIoc (s : ℝ) (t : ℝ), ∀ p : Samp U N,
      ‖Jd u p‖ ≤ R := by
    intro u hu p
    rw [Set.uIoc_of_le (by exact_mod_cast hst)] at hu
    have hu0 : 0 ≤ u := le_trans (by exact_mod_cast s.2) hu.1.le
    have hut : u ≤ (t : ℝ) := hu.2
    have hcoe : (u.toNNReal : ℝ) = u := Real.coe_toNNReal u hu0
    have hutNN : u.toNNReal ≤ t := by
      have : (u.toNNReal : ℝ) ≤ (t : ℝ) := by rw [hcoe]; exact hut
      exact NNReal.coe_le_coe.mp this
    have hG : |G p| ≤ max B 0 := by
      calc |G p| ≤ B := hB p
        _ ≤ max B 0 := le_max_left _ _
    have hgen := hgenBd p u.toNNReal
    have hdψ : |d u.toNNReal p * ψ (Z u.toNNReal p)|
        ≤ 2 * Cc * K := by
      rw [abs_mul]
      have hdval : |d u.toNNReal p| ≤ 2 * Cc := by
        dsimp [d]
        calc |c u.toNNReal p + Cc| ≤ |c u.toNNReal p| + |Cc| := abs_add_le _ _
          _ ≤ Cc + Cc := by
              rw [abs_of_nonneg hCc]; linarith [hcb u.toNNReal p]
          _ = 2 * Cc := by ring
      have hψval := hψ.bound0 (Z u.toNNReal p)
      exact mul_le_mul hdval hψval (abs_nonneg _) (by positivity)
    have hdiff : |genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)
        - d u.toNNReal p * ψ (Z u.toNNReal p)|
        ≤ (k : ℝ) * K * (M + C + 3 * |σ|) + 2 * Cc * K := by
      calc |genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)
            - d u.toNNReal p * ψ (Z u.toNNReal p)|
          ≤ |genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)|
            + |d u.toNNReal p * ψ (Z u.toNNReal p)| := abs_sub _ _
        _ ≤ _ := by linarith
    have hexp := hExpBound p u.toNNReal hutNN
    rw [Real.norm_eq_abs] at *
    dsimp [Jd]
    rw [abs_mul, abs_mul]
    have h1 : |G p| * |Real.exp (-A' u.toNNReal p)|
        ≤ max B 0 * Real.exp (2 * Cc * (t : ℝ)) := by
      exact mul_le_mul hG hexp (abs_nonneg _) (le_trans (abs_nonneg _) hG)
    have h2 : |Real.exp (-A' u.toNNReal p)|
        * |genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)
            - d u.toNNReal p * ψ (Z u.toNNReal p)|
        ≤ Real.exp (2 * Cc * (t : ℝ)) *
            ((k : ℝ) * K * (M + C + 3 * |σ|) + 2 * Cc * K) := by
      exact mul_le_mul hexp hdiff (abs_nonneg _) (Real.exp_pos _).le
    calc |G p| * (|Real.exp (-A' u.toNNReal p)|
          * |genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)
              - d u.toNNReal p * ψ (Z u.toNNReal p)|)
        = (|G p| * |Real.exp (-A' u.toNNReal p)|)
            * |genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)
              - d u.toNNReal p * ψ (Z u.toNNReal p)| := by ring
      _ ≤ (max B 0 * Real.exp (2 * Cc * (t : ℝ))) *
            ((k : ℝ) * K * (M + C + 3 * |σ|) + 2 * Cc * K) := by
          exact mul_le_mul h1 hdiff (abs_nonneg _)
            (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)
      _ = R := by ring
  -- Integrability of the joint integrand on the restricted product.
  have hJint : Integrable (Function.uncurry Jd)
      ((volume.restrict (Set.uIoc (s : ℝ) (t : ℝ))).prod (Pr (N := N) ν W)) := by
    haveI : IsFiniteMeasure (volume.restrict (Set.uIoc (s : ℝ) (t : ℝ))) := by
      rw [isFiniteMeasure_restrict, Real.volume_uIoc]
      simp
    have hae : ∀ᵐ q ∂((volume.restrict (Set.uIoc (s : ℝ) (t : ℝ))).prod
        (Pr (N := N) ν W)), ‖Function.uncurry Jd q‖ ≤ R := by
      have hsec : MeasurableSet {q : ℝ × Samp U N | q.1 ∈ Set.uIoc (s : ℝ) (t : ℝ)} :=
        measurableSet_uIoc.preimage measurable_fst
      have hmem : ∀ᵐ q ∂((volume.restrict (Set.uIoc (s : ℝ) (t : ℝ))).prod
          (Pr (N := N) ν W)), q.1 ∈ Set.uIoc (s : ℝ) (t : ℝ) := by
        refine (Measure.ae_prod_mem_iff_ae_ae_mem hsec).mpr ?_
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
        exact ae_of_all _ fun y => hx
      filter_upwards [hmem] with q hq
      exact hRbound q.1 hq q.2
    exact Integrable.of_bound hJmeas.aestronglyMeasurable R hae
  -- Swap the time and probability integrals.
  have hswap := (intervalIntegral_integral_swap (a := (s : ℝ)) (b := (t : ℝ))
    (μ := Pr (N := N) ν W) (f := Jd) hJint).symm
  -- Positive Dynkin identity, with `G` moved inside and the indicator simplified.
  have hposR : ∫ p, G p * (Real.exp (-A' t p) * ψ (Z t p)) ∂(Pr (N := N) ν W)
      - ∫ p, G p * (Real.exp (-A' s p) * ψ (Z s p)) ∂(Pr (N := N) ν W)
      = ∫ p, (∫ u in (s : ℝ)..(t : ℝ), Jd u p) ∂(Pr (N := N) ν W) := by
    rw [hpos]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only
    have hinner : (∫ u in (s : ℝ)..(t : ℝ),
          (if live (⊤ : ℝ≥0∞) u then
            Real.exp (-A' u.toNNReal p) *
              (genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)
                - d u.toNNReal p * ψ (Z u.toNNReal p)) else 0))
        = ∫ u in (s : ℝ)..(t : ℝ),
            Real.exp (-A' u.toNNReal p) *
              (genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)
                - d u.toNNReal p * ψ (Z u.toNNReal p)) := by
      refine intervalIntegral.integral_congr fun u _ => ?_
      rw [if_pos (show live (⊤ : ℝ≥0∞) u from ENNReal.coe_lt_top)]
    rw [hinner, ← intervalIntegral.integral_const_mul]
  -- The two sides of the shifted identity in real-time notation.
  let FdR : ℝ → ℝ := fun u =>
    ∫ p, G p * (Real.exp (-A' u.toNNReal p) * ψ (Z u.toNNReal p)) ∂(Pr (N := N) ν W)
  have hFdR_nn (r : ℝ≥0) : FdR (r : ℝ) =
      ∫ p, G p * (Real.exp (-A' r p) * ψ (Z r p)) ∂(Pr (N := N) ν W) := by
    dsimp [FdR]
    rw [Real.toNNReal_coe]
  have hFd_eq : FdR (t : ℝ) - FdR (s : ℝ) =
      ∫ u in (s : ℝ)..(t : ℝ), ∫ p, Jd u p ∂(Pr (N := N) ν W) := by
    rw [hFdR_nn s, hFdR_nn t]
    rw [← hswap]
    exact hposR
  let HdFun : ℝ → ℝ := fun u => ∫ p, Jd u p ∂(Pr (N := N) ν W)
  have hHdFun_meas : Measurable HdFun := by
    have hsm : StronglyMeasurable (Function.uncurry Jd) := hJmeas.stronglyMeasurable
    exact (hsm.integral_prod_right' (ν := Pr (N := N) ν W)).measurable
  have hFd_eq_any : ∀ r : ℝ≥0, s ≤ r → r ≤ t →
      FdR (r : ℝ) - FdR (s : ℝ) = ∫ u in (s : ℝ)..(r : ℝ), HdFun u := by
    intro r hsr hrt
    have hJint_r : Integrable (Function.uncurry Jd)
        ((volume.restrict (Set.uIoc (s : ℝ) (r : ℝ))).prod (Pr (N := N) ν W)) := by
      have hsub : Set.uIoc (s : ℝ) (r : ℝ) ⊆ Set.uIoc (s : ℝ) (t : ℝ) := by
        intro x hx
        rw [Set.uIoc_of_le (by exact_mod_cast hsr)] at hx
        rw [Set.uIoc_of_le (by exact_mod_cast hst)]
        exact ⟨hx.1, hx.2.trans (by exact_mod_cast hrt)⟩
      exact hJint.mono_measure (Measure.prod_mono
        (Measure.restrict_mono hsub le_rfl) le_rfl)
    have hpos_r := dynkin_killed (ν := ν) hW hS hσ hkill hψ hsr hG hB
    have hswap_r := (intervalIntegral_integral_swap (a := (s : ℝ)) (b := (r : ℝ))
      (μ := Pr (N := N) ν W) (f := Jd) hJint_r).symm
    have hposR_r : ∫ p, G p * (Real.exp (-A' r p) * ψ (Z r p)) ∂(Pr (N := N) ν W)
        - ∫ p, G p * (Real.exp (-A' s p) * ψ (Z s p)) ∂(Pr (N := N) ν W)
        = ∫ p, (∫ u in (s : ℝ)..(r : ℝ), Jd u p) ∂(Pr (N := N) ν W) := by
      rw [hpos_r]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      dsimp only
      have hinner : (∫ u in (s : ℝ)..(r : ℝ),
            (if live (⊤ : ℝ≥0∞) u then
              Real.exp (-A' u.toNNReal p) *
                (genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)
                  - d u.toNNReal p * ψ (Z u.toNNReal p)) else 0))
          = ∫ u in (s : ℝ)..(r : ℝ),
              Real.exp (-A' u.toNNReal p) *
                (genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)
                  - d u.toNNReal p * ψ (Z u.toNNReal p)) := by
        refine intervalIntegral.integral_congr fun u _ => ?_
        rw [if_pos (show live (⊤ : ℝ≥0∞) u from ENNReal.coe_lt_top)]
      rw [hinner, ← intervalIntegral.integral_const_mul]
    have hFdR_nn_r : FdR (r : ℝ) =
        ∫ p, G p * (Real.exp (-A' r p) * ψ (Z r p)) ∂(Pr (N := N) ν W) := by
      dsimp [FdR]
      rw [Real.toNNReal_coe]
    rw [hFdR_nn s, hFdR_nn_r, ← hswap_r]
    exact hposR_r
  have hout_meas : Measurable
      (fun u : ℝ => ∫ p, trkX2_shiftedJ σ ψ Z b c Cc A G u p ∂(Pr (N := N) ν W)) := by
    simpa only [HdFun, Jd, A', d, trkX2_shiftedJ] using hHdFun_meas
  have hout_bound : ∀ u ∈ Set.uIoc (s : ℝ) (t : ℝ), ∀ p : Samp U N,
      ‖trkX2_shiftedJ σ ψ Z b c Cc A G u p‖ ≤ trkX2_shiftedNormBound B k K M C σ Cc (t : ℝ) := by
    intro u hu p
    have h := hRbound u hu p
    simpa only [Jd, A', d, trkX2_shiftedJ, trkX2_shiftedNormBound, R] using h
  have hout_fd : ∀ (r : ℝ≥0), s ≤ r → r ≤ t →
      (∫ p, G p * (Real.exp (-(A r p + Cc * (r : ℝ))) * ψ (Z r p))
          ∂(Pr (N := N) ν W))
        - ∫ p, G p * (Real.exp (-(A s p + Cc * (s : ℝ))) * ψ (Z s p))
          ∂(Pr (N := N) ν W)
      = ∫ u in (s : ℝ)..(r : ℝ),
          ∫ p, trkX2_shiftedJ σ ψ Z b c Cc A G u p ∂(Pr (N := N) ν W) := by
    intro r hsr hrt
    have h := hFd_eq_any r hsr hrt
    simpa only [FdR, HdFun, Jd, A', d, trkX2_shiftedJ, Real.toNNReal_coe] using h
  exact ⟨hgenBd, hAbound, hAcont, hout_meas, hout_bound, hout_fd⟩

end VPFPChaos.Tracking.X2
