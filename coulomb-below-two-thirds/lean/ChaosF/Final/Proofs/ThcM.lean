module

public import ChaosF.Final.Proofs.ThcSplit
public import ChaosF.Final.Proofs.ThcLik
public import ChaosF.Final.Proofs.ThbSkel
public import ChaosF.Gen.Defs

/-! # Thermal part, item (4): the functional `M_t = Lambda_t + gamma B_t` along the flow.

* `thc_M_deriv` (4a): for `Z0` good and `t` in `[0,T]`, `M(s) = Lambda_s(Z0) + gamma thb_B(s, Z_s)` is differentiable with
  derivative `m t = likelihoodRate(Z_t) - gamma q sum_{i<j} centred(vK)(Z_t)`, and `|m t - scoreSumS (thc_A) (Z_t)|` is the
  rate error `|likelihoodRate - scoreSumS (score f)|` (the `gamma`-terms cancel by `thc_split`).  The rate error bound is an
  explicit hypothesis `hRate` (item (2), file ThcRate).
* `thc_integrate_error`: integration of `|V - Q| <= R` with `R` continuous (Gronwall-free comparison).
* `thc_M_integrate` (4b): `|M_t - M_0| <= |int_0^t scoreSumS (thc_A) (Z_u) du| + B0 int_0^t (1 + meanspeed Z_u) du`, with
  `M_0 = gamma thb_B(0, Z0)`.  Continuity of `u |-> scoreSumS (thc_A) (Z_u)` on `[0,T]` is an explicit hypothesis `hQc`
  (the thermal analogue of the path continuity of Section 4; not yet proved here). -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Filter Topology RepulsiveChaos
open scoped ContDiff
open ChaosF.Proofs ChaosF.BarrierProofs

/-- The average speed `N^{-1} sum_i |v_i|` of a configuration. -/
noncomputable def thc_meanspeed {N : ℕ} (Z : Config N) : ℝ := (N : ℝ)⁻¹ * ∑ i, ‖(Z i).2‖

/-- Each particle's phase is continuous along the flow of a good datum. -/
lemma thc_flow_cont {N : ℕ} (ζ : ℝ → ℝ) (β : ℝ) (Z : Config N) (hZ : Z ∈ goodInitial ζ β) (i : Fin N) :
    Continuous (fun u => particleFlow ζ β u Z i) :=
  continuous_iff_continuousAt.2 fun u => ((hasDerivAt_pi.1 (thb_flow_hasDeriv ζ β Z hZ u)) i).continuousAt

/-- The average speed is continuous along the flow of a good datum. -/
lemma thc_meanspeed_flow_cont {N : ℕ} (ζ : ℝ → ℝ) (β : ℝ) (Z : Config N) (hZ : Z ∈ goodInitial ζ β) :
    Continuous (fun u => thc_meanspeed (particleFlow ζ β u Z)) := by
  unfold thc_meanspeed
  have hi : ∀ i : Fin N, Continuous (fun u => ‖(particleFlow ζ β u Z i).2‖) := fun i =>
    continuous_norm.comp (continuous_snd.comp (thc_flow_cont ζ β Z hZ i))
  fun_prop

/-- Integration of an error `|V - Q| <= R` with continuous `R`: `|M_t - M_0| <= |int Q| + int R` on `[0,T]`. -/
theorem thc_integrate_error {T : ℝ} (hT : 0 ≤ T) (M V Q R : ℝ → ℝ) (hMd : ∀ t ∈ Icc 0 T, HasDerivAt M (V t) t)
    (hQc : ContinuousOn Q (Icc 0 T)) (hRc : ContinuousOn R (Icc 0 T))
    (hErr : ∀ t ∈ Icc 0 T, |V t - Q t| ≤ R t) :
    ∀ t ∈ Icc 0 T, |M t - M 0| ≤ |∫ u in (0:ℝ)..t, Q u| + ∫ u in (0:ℝ)..t, R u := by
  intro t ht
  have hsub : ∀ s ∈ Icc 0 T, Icc (0:ℝ) s ⊆ Icc 0 T := fun s hs x hx => ⟨hx.1, hx.2.trans hs.2⟩
  have hQint : ∀ s ∈ Icc 0 T, IntervalIntegrable Q volume 0 s := fun s hs =>
    (hQc.mono (hsub s hs)).intervalIntegrable_of_Icc hs.1
  have hRint : ∀ s ∈ Icc 0 T, IntervalIntegrable R volume 0 s := fun s hs =>
    (hRc.mono (hsub s hs)).intervalIntegrable_of_Icc hs.1
  have hPc : ContinuousOn (fun s => ∫ u in (0:ℝ)..s, Q u) (Icc 0 T) := by
    have h := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := T) (μ := volume) (f := Q)
      (hQc.integrableOn_Icc.mono_set (by rw [uIcc_of_le hT]))
    rwa [uIcc_of_le hT] at h
  have hRc' : ContinuousOn (fun s => ∫ u in (0:ℝ)..s, R u) (Icc 0 T) := by
    have h := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := T) (μ := volume) (f := R)
      (hRc.integrableOn_Icc.mono_set (by rw [uIcc_of_le hT]))
    rwa [uIcc_of_le hT] at h
  have hMc : ContinuousOn M (Icc 0 T) := fun x hx => (hMd x hx).continuousAt.continuousWithinAt
  have hPd : ∀ x ∈ Ioo 0 T, HasDerivAt (fun s => ∫ u in (0:ℝ)..s, Q u) (Q x) x := fun x hx =>
    intervalIntegral.integral_hasDerivAt_right (hQint x (Ioo_subset_Icc_self hx))
      ((hQc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
      ((hQc.mono Ioo_subset_Icc_self).continuousAt (isOpen_Ioo.mem_nhds hx))
  have hRd : ∀ x ∈ Ioo 0 T, HasDerivAt (fun s => ∫ u in (0:ℝ)..s, R u) (R x) x := fun x hx =>
    intervalIntegral.integral_hasDerivAt_right (hRint x (Ioo_subset_Icc_self hx))
      ((hRc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
      ((hRc.mono Ioo_subset_Icc_self).continuousAt (isOpen_Ioo.mem_nhds hx))
  have hD : Convex ℝ (Icc (0:ℝ) T) := convex_Icc 0 T
  have hint : interior (Icc (0:ℝ) T) = Ioo 0 T := interior_Icc
  -- G1 = int R - (M - M0 - int Q) and G2 = int R + (M - M0 - int Q) are monotone on [0,T]
  have hG1 : MonotoneOn (fun s => (∫ u in (0:ℝ)..s, R u) - (M s - M 0 - ∫ u in (0:ℝ)..s, Q u)) (Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => R x - (V x - Q x)) hD ?_ ?_ ?_
    · exact hRc'.sub ((hMc.sub continuousOn_const).sub hPc)
    · intro x hx
      rw [hint] at hx
      have hM' : HasDerivAt (fun s => M s - M 0 - ∫ u in (0:ℝ)..s, Q u) (V x - Q x) x :=
        ((hMd x (Ioo_subset_Icc_self hx)).sub_const (M 0)).sub (hPd x hx)
      exact ((hRd x hx).sub hM').hasDerivWithinAt
    · intro x hx
      rw [hint] at hx
      have := hErr x (Ioo_subset_Icc_self hx)
      have h2 := le_abs_self (V x - Q x)
      linarith
  have hG2 : MonotoneOn (fun s => (∫ u in (0:ℝ)..s, R u) + (M s - M 0 - ∫ u in (0:ℝ)..s, Q u)) (Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => R x + (V x - Q x)) hD ?_ ?_ ?_
    · exact hRc'.add ((hMc.sub continuousOn_const).sub hPc)
    · intro x hx
      rw [hint] at hx
      have hM' : HasDerivAt (fun s => M s - M 0 - ∫ u in (0:ℝ)..s, Q u) (V x - Q x) x :=
        ((hMd x (Ioo_subset_Icc_self hx)).sub_const (M 0)).sub (hPd x hx)
      exact ((hRd x hx).add hM').hasDerivWithinAt
    · intro x hx
      rw [hint] at hx
      have := hErr x (Ioo_subset_Icc_self hx)
      have h3 := neg_le_of_abs_le this
      linarith
  have hP0 : (∫ u in (0:ℝ)..(0:ℝ), Q u) = 0 := intervalIntegral.integral_same
  have hR0 : (∫ u in (0:ℝ)..(0:ℝ), R u) = 0 := intervalIntegral.integral_same
  have h1 := hG1 ⟨le_refl 0, hT⟩ ht ht.1
  have h2 := hG2 ⟨le_refl 0, hT⟩ ht ht.1
  simp only [hP0, hR0, sub_self, sub_zero, add_zero, zero_add] at h1 h2
  have hb : |M t - M 0 - ∫ u in (0:ℝ)..t, Q u| ≤ ∫ u in (0:ℝ)..t, R u := abs_le.2 ⟨by linarith, by linarith⟩
  calc |M t - M 0| = |(M t - M 0 - ∫ u in (0:ℝ)..t, Q u) + ∫ u in (0:ℝ)..t, Q u| := by congr 1; ring
    _ ≤ |M t - M 0 - ∫ u in (0:ℝ)..t, Q u| + |∫ u in (0:ℝ)..t, Q u| := abs_add_le _ _
    _ ≤ |∫ u in (0:ℝ)..t, Q u| + ∫ u in (0:ℝ)..t, R u := by linarith


/-- Item (4a): the functional `M_s = Lambda_s(Z0) + gamma thb_B(s, Z_s)` has a derivative `m t` along the flow, and
`m t - scoreSumS (thc_A) (Z_t)` is the rate error `likelihoodRate - scoreSumS (score f)` (the gamma-terms cancel). -/
theorem thc_M_deriv {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f) {ζ : ℝ → ℝ}
    (hζ : Cutoff ζ) {β : ℝ} {N : ℕ} (hN : 1 ≤ N) (Z₀ : Config N) (hZ : Z₀ ∈ goodInitial ζ β) {B₀ : ℝ}
    (hRate : ∀ t ∈ Icc 0 T, ∀ W : Config N,
      |General.likelihoodRate (coreForce ζ (coreRadius β N)) f t W -
        scoreSumS (score f) f (coreForce ζ (coreRadius β N)) t W| ≤ B₀ * (1 + thc_meanspeed W)) :
    ∃ m : ℝ → ℝ, ∀ t ∈ Icc 0 T,
      HasDerivAt (fun s => General.likelihood (coreForce ζ (coreRadius β N)) f s Z₀ +
        γ * thb_B ζ (coreRadius β N) f s (particleFlow ζ β s Z₀)) (m t) t ∧
      |m t - scoreSumS (thc_A γ f) f (coreForce ζ (coreRadius β N)) t (particleFlow ζ β t Z₀)| ≤
        B₀ * (1 + thc_meanspeed (particleFlow ζ β t Z₀)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hε : 0 < coreRadius β N := by unfold coreRadius; exact Real.rpow_pos_of_pos hNpos _
  have hZ' : Z₀ ∈ General.goodInitial (coreForce ζ (coreRadius β N)) := hZ
  have hΛ := (thc_likelihood_derivative hf hζ hε hN).2 Z₀ hZ'
  refine ⟨fun t => General.likelihoodRate (coreForce ζ (coreRadius β N)) f t (particleFlow ζ β t Z₀) +
      γ * (-(charge N) * pairSum Finset.univ
        (centreKernel (markLaw f t) (thb_vK ζ (coreRadius β N))) (particleFlow ζ β t Z₀)), fun t ht => ⟨?_, ?_⟩⟩
  · have ht' : t ∈ paddedWindow T pad := ⟨by linarith [ht.1, hf.pad_pos], by linarith [ht.2, hf.pad_pos]⟩
    have hΛd := hΛ t ht
    have hBd : HasDerivAt (fun s => thb_B ζ (coreRadius β N) f s (particleFlow ζ β s Z₀))
        (-(charge N) * pairSum Finset.univ
          (centreKernel (markLaw f t) (thb_vK ζ (coreRadius β N))) (particleFlow ζ β t Z₀)) t :=
      thb_B_deriv hf.toBaseData hζ Z₀ hZ ht'
    exact hΛd.add (hBd.const_mul γ)
  · have ht' : t ∈ paddedWindow T pad := ⟨by linarith [ht.1, hf.pad_pos], by linarith [ht.2, hf.pad_pos]⟩
    have hsplit : scoreSumS (score f) f (coreForce ζ (coreRadius β N)) t (particleFlow ζ β t Z₀) =
        scoreSumS (thc_A γ f) f (coreForce ζ (coreRadius β N)) t (particleFlow ζ β t Z₀) +
          γ * (charge N * pairSum Finset.univ
            (centreKernel (markLaw f t) (thb_vK ζ (coreRadius β N))) (particleFlow ζ β t Z₀)) :=
      thc_split hf hζ hε ht' (particleFlow ζ β t Z₀)
    have key : (General.likelihoodRate (coreForce ζ (coreRadius β N)) f t (particleFlow ζ β t Z₀) +
        γ * (-(charge N) * pairSum Finset.univ
          (centreKernel (markLaw f t) (thb_vK ζ (coreRadius β N))) (particleFlow ζ β t Z₀))) -
        scoreSumS (thc_A γ f) f (coreForce ζ (coreRadius β N)) t (particleFlow ζ β t Z₀) =
        General.likelihoodRate (coreForce ζ (coreRadius β N)) f t (particleFlow ζ β t Z₀) -
          scoreSumS (score f) f (coreForce ζ (coreRadius β N)) t (particleFlow ζ β t Z₀) := by
      linear_combination hsplit
    rw [key]
    exact hRate t ht _

/-- Item (4b): integrated form. `|M_t - M_0| <= |int_0^t scoreSumS (thc_A) (Z_u) du| + B0 int_0^t (1 + meanspeed Z_u) du`,
with `M_0 = gamma thb_B(0, Z0)`.  The continuity `hQc` of `u |-> scoreSumS (thc_A) (Z_u)` on `[0,T]` is an input. -/
theorem thc_M_integrate {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f) {ζ : ℝ → ℝ}
    (hζ : Cutoff ζ) {β : ℝ} {N : ℕ} (hN : 1 ≤ N) (Z₀ : Config N) (hZ : Z₀ ∈ goodInitial ζ β) {B₀ : ℝ}
    (hRate : ∀ t ∈ Icc 0 T, ∀ W : Config N,
      |General.likelihoodRate (coreForce ζ (coreRadius β N)) f t W -
        scoreSumS (score f) f (coreForce ζ (coreRadius β N)) t W| ≤ B₀ * (1 + thc_meanspeed W))
    (hQc : ContinuousOn (fun u => scoreSumS (thc_A γ f) f (coreForce ζ (coreRadius β N)) u
      (particleFlow ζ β u Z₀)) (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    |(General.likelihood (coreForce ζ (coreRadius β N)) f t Z₀ +
        γ * thb_B ζ (coreRadius β N) f t (particleFlow ζ β t Z₀)) -
      γ * thb_B ζ (coreRadius β N) f 0 Z₀| ≤
      |∫ u in (0:ℝ)..t, scoreSumS (thc_A γ f) f (coreForce ζ (coreRadius β N)) u (particleFlow ζ β u Z₀)| +
        ∫ u in (0:ℝ)..t, B₀ * (1 + thc_meanspeed (particleFlow ζ β u Z₀)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hε : 0 < coreRadius β N := by unfold coreRadius; exact Real.rpow_pos_of_pos hNpos _
  have hZ' : Z₀ ∈ General.goodInitial (coreForce ζ (coreRadius β N)) := hZ
  have hΛ0 : General.likelihood (coreForce ζ (coreRadius β N)) f 0 Z₀ = 0 :=
    (thc_likelihood_derivative hf hζ hε hN).1 Z₀
  have hflow0 : particleFlow ζ β 0 Z₀ = Z₀ := bf_flow_zero (coreForce ζ (coreRadius β N)) Z₀
  obtain ⟨m, hm⟩ := thc_M_deriv hf hζ hN Z₀ hZ hRate
  have hT : 0 ≤ T := hf.T_pos.le
  have hRc : ContinuousOn (fun u => B₀ * (1 + thc_meanspeed (particleFlow ζ β u Z₀))) (Icc 0 T) :=
    (continuous_const.mul (continuous_const.add (thc_meanspeed_flow_cont ζ β Z₀ hZ))).continuousOn
  have hmain := thc_integrate_error hT
    (fun s => General.likelihood (coreForce ζ (coreRadius β N)) f s Z₀ +
      γ * thb_B ζ (coreRadius β N) f s (particleFlow ζ β s Z₀))
    m
    (fun u => scoreSumS (thc_A γ f) f (coreForce ζ (coreRadius β N)) u (particleFlow ζ β u Z₀))
    (fun u => B₀ * (1 + thc_meanspeed (particleFlow ζ β u Z₀)))
    (fun s hs => (hm s hs).1) hQc hRc (fun s hs => (hm s hs).2) t ht
  have hM0 : (General.likelihood (coreForce ζ (coreRadius β N)) f 0 Z₀ +
      γ * thb_B ζ (coreRadius β N) f 0 (particleFlow ζ β 0 Z₀)) = γ * thb_B ζ (coreRadius β N) f 0 Z₀ := by
    rw [hΛ0, hflow0, zero_add]
  simpa only [hM0] using hmain

end ChaosF
