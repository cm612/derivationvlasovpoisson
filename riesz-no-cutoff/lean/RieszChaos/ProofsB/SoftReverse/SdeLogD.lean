module

public import RieszChaos.ProofsB.SoftReverse.SdeXi
public import RieszChaos.ProofsB.SoftReverse.SdkBound

/-! # Analytic helpers for the log-likelihood expansion (prefix `sde_`, for item (3))

* `sde_ftc_of_hasDeriv`: fundamental theorem of calculus for a function whose derivative is
  everywhere (on the open interval) given and bounded;
* `sde_score_inner`: the velocity score is the velocity derivative of `log g`;
* `sde_log_deriv`: along a particle path the log-density has the derivative
  `⟪velocityScore, acc - E⟫` (Vlasov equation plus the characteristic ODE);
* `sde_acc_bound`: a crude bound on the particle acceleration. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.ProofsB.SoftUniform

/-- A derivative which exists on `(a,b)` and is bounded there is interval integrable. -/
lemma sde_intervalIntegrable_of_hasDeriv {F f : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hderiv : ∀ r ∈ Ioo a b, HasDerivAt F (f r) r)
    (hbd : ∀ r ∈ Ioo a b, |f r| ≤ M) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
  have hmeas : Measurable ((Ioo a b).indicator (deriv F)) :=
    (measurable_deriv F).indicator measurableSet_Ioo
  have hind : ∀ r ∈ Ioo a b, (Ioo a b).indicator (deriv F) r = f r := fun r hr => by
    rw [indicator_of_mem hr]
    exact (hderiv r hr).deriv
  have hgint : IntegrableOn ((Ioo a b).indicator (deriv F)) (Ioo a b) := by
    refine Measure.integrableOn_of_bounded (M := M) measure_Ioo_lt_top.ne
      hmeas.aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioo (fun r hr => ?_)
    rw [hind r hr, Real.norm_eq_abs]
    exact hbd r hr
  exact hgint.congr_fun (fun r hr => hind r hr) measurableSet_Ioo

/-- The fundamental theorem of calculus for a bounded derivative on `(a,b)`. -/
lemma sde_ftc_of_hasDeriv {F f : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn F (Icc a b))
    (hderiv : ∀ r ∈ Ioo a b, HasDerivAt F (f r) r)
    (hbd : ∀ r ∈ Ioo a b, |f r| ≤ M) :
    ∫ r in a..b, f r = F b - F a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont
    (fun r hr => hderiv r hr) (sde_intervalIntegrable_of_hasDeriv hab hderiv hbd)

/-- The velocity score is the velocity-gradient of `log g`: its pairing with a vector `w` is
`g⁻¹ · (the derivative of g in the velocity direction w)`. -/
lemma sde_score_inner {g : ℝ → Phase → ℝ} {r : ℝ} {x : Phase}
    (DGf : ℝ × Phase →L[ℝ] ℝ) (hG : HasFDerivAt (fun p : ℝ × Phase => g p.1 p.2) DGf (r, x))
    (hpos : g r x ≠ 0) (w : Pos) :
    ⟪velocityScore g r x, w⟫_ℝ = (g r x)⁻¹ * DGf ((0 : ℝ), ((0 : Pos), w)) := by
  have hφ : HasFDerivAt (fun v : Pos => ((r, (x.1, v)) : ℝ × Phase))
      ((ContinuousLinearMap.inr ℝ ℝ Phase).comp (ContinuousLinearMap.inr ℝ Pos Pos)) x.2 :=
    HasFDerivAt.comp x.2 (hasFDerivAt_prodMk_right r x) (hasFDerivAt_prodMk_right x.1 x.2)
  have hG' : HasFDerivAt (fun p : ℝ × Phase => g p.1 p.2) DGf
      ((fun v : Pos => ((r, (x.1, v)) : ℝ × Phase)) x.2) := hG
  have hh := HasFDerivAt.comp x.2 hG' hφ
  have hlog : HasFDerivAt (fun v : Pos => Real.log (g r (x.1, v)))
      ((g r x)⁻¹ • DGf.comp ((ContinuousLinearMap.inr ℝ ℝ Phase).comp (ContinuousLinearMap.inr ℝ Pos Pos))) x.2 :=
    hh.log hpos
  have hsc : velocityScore g r x
      = gradient (fun v : Pos => Real.log (g r (x.1, v))) x.2 := by
    unfold velocityScore
    rw [ite_eq_right_iff.mpr (fun h => absurd h hpos)]
  rw [hsc, gradient, hlog.fderiv, InnerProductSpace.toDual_symm_apply]
  simp [smul_eq_mul]

/-- Along a particle path the log-density `log g_τ(S_τ Z_i)` has derivative
`⟪velocityScore, acc_i - E_τ(x_i)⟫` at interior times. -/
lemma sde_log_deriv {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {N : ℕ} {S : ℝ → Config N → Config N}
    (hD : SdyData C d T χ g Φ) (hS : IsRegularisedParticleFlow χ d S) (Z : Config N)
    {r : ℝ} (hr : r ∈ Ioo 0 T) (i : Fin N) :
    HasDerivAt (fun τ => Real.log (g τ (S τ Z i)))
      ⟪velocityScore g r (S r Z i),
        regularisedAcceleration χ d (S r Z) i
          - regularisedRieszField 2 χ d g r (position (S r Z i))⟫_ℝ r := by
  have hr' : r ∈ softTimeInterval T := Ioo_subset_Icc_self hr
  have hgC : ContDiffAt ℝ 1 (fun p : ℝ × Phase => g p.1 p.2) (r, S r Z i) :=
    hD.regularity.joint_contDiff.contDiffAt (sde_mem_nhds_Ioo hr (S r Z i))
  have hG : HasFDerivAt (fun p : ℝ × Phase => g p.1 p.2)
      (fderiv ℝ (fun p : ℝ × Phase => g p.1 p.2) (r, S r Z i)) (r, S r Z i) :=
    (hgC.differentiableAt (by simp)).hasFDerivAt
  set DG := fderiv ℝ (fun p : ℝ × Phase => g p.1 p.2) (r, S r Z i) with hDG
  have hcurve : HasDerivAt (fun τ : ℝ => (τ, S τ Z i))
      ((1 : ℝ), regularisedParticleField χ d (S r Z) i) r :=
    (hasDerivAt_id r).prodMk ((hasDerivAt_pi.mp (hS.deriv r Z)) i)
  have hgd : HasDerivAt (fun τ => g τ (S τ Z i)) (DG ((1 : ℝ), regularisedParticleField χ d (S r Z) i)) r :=
    HasFDerivAt.comp_hasDerivAt (f := fun τ : ℝ => (τ, S τ Z i)) r hG hcurve
  have hpos : g r (S r Z i) ≠ 0 := (hD.pos r hr' (S r Z i)).ne'
  have hlog := hgd.log hpos
  have hV : DG ((1 : ℝ), (velocity (S r Z i), regularisedRieszField 2 χ d g r (position (S r Z i)))) = 0 := by
    have hz := hD.classical.equation r hr' (S r Z i)
    rw [fderivWithin_of_mem_nhds (sde_mem_nhds_Ioo hr (S r Z i))] at hz
    exact hz
  have hsplit : DG ((1 : ℝ), regularisedParticleField χ d (S r Z) i)
      = DG ((1 : ℝ), (velocity (S r Z i), regularisedRieszField 2 χ d g r (position (S r Z i))))
        + DG ((0 : ℝ), ((0 : Pos), regularisedAcceleration χ d (S r Z) i
          - regularisedRieszField 2 χ d g r (position (S r Z i)))) := by
    rw [← map_add]
    congr 1
    refine Prod.ext (by simp) (Prod.ext ?_ ?_)
    · simp [regularisedParticleField, configVelocity]
    · simp [regularisedParticleField, configVelocity]
  have hL := sde_score_inner DG hG hpos
    (regularisedAcceleration χ d (S r Z) i - regularisedRieszField 2 χ d g r (position (S r Z i)))
  rw [hsplit, hV, zero_add] at hlog
  convert hlog using 1
  rw [hL, div_eq_inv_mul]

/-- A crude bound on the particle acceleration, uniform in the configuration. -/
lemma sde_acc_bound {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {N : ℕ} (hN : 1 ≤ N) (Z : Config N) (i : Fin N) :
    ‖regularisedAcceleration χ d Z i‖ ≤ C * (1 / d ^ 2) * N := by
  have hC0 : 0 ≤ C := le_trans zero_le_one hD.C_one
  have hd := hD.d_pos
  have hK : ∀ j : Fin N, ‖regularisedKernel 2 χ d (configPosition Z i - configPosition Z j)‖
      ≤ C * (1 / d ^ 2) := fun j =>
    (hD.ker _).trans (mul_le_mul_of_nonneg_left (sdk_E_le hd _) hC0)
  have hsum : ‖∑ j ∈ Finset.univ.erase i, regularisedKernel 2 χ d (configPosition Z i - configPosition Z j)‖
      ≤ (Finset.univ.erase i).card • (C * (1 / d ^ 2)) := by
    refine (norm_sum_le _ _).trans ?_
    exact Finset.sum_le_card_nsmul _ _ _ (fun j _ => hK j)
  have hcard : ((Finset.univ.erase i).card : ℝ) ≤ N := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    exact_mod_cast Nat.sub_le N 1
  unfold regularisedAcceleration
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))]
  have hNpos : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
  rw [nsmul_eq_mul] at hsum
  have hcst : (0 : ℝ) ≤ C * (1 / d ^ 2) := mul_nonneg hC0 (by positivity)
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · omega
  · have hNr : (0 : ℝ) < N := by exact_mod_cast hpos
    calc (N : ℝ)⁻¹ * ‖∑ j ∈ Finset.univ.erase i, regularisedKernel 2 χ d (configPosition Z i - configPosition Z j)‖
        ≤ (N : ℝ)⁻¹ * (((Finset.univ.erase i).card : ℝ) * (C * (1 / d ^ 2))) :=
          mul_le_mul_of_nonneg_left (by simpa [nsmul_eq_mul] using hsum) (inv_nonneg.2 hNpos)
      _ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (C * (1 / d ^ 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hcst) (inv_nonneg.2 hNpos)
      _ = C * (1 / d ^ 2) := by field_simp
      _ ≤ C * (1 / d ^ 2) * N := by
          have : (1 : ℝ) ≤ N := by exact_mod_cast hN
          nlinarith [hcst]

end RieszChaos.ProofsB
