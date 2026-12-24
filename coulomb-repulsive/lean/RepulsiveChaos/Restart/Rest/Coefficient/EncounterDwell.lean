module
public import RepulsiveChaos.Restart.Rest.Coefficient.ExteriorImpulse
public import RepulsiveChaos.Step.Rest.ReferenceDwell
public import RepulsiveChaos.Step.Rest.PriceBinGeometry

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

/-- Absolute velocity is unrestricted. -/
theorem encounter_velocity_change {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad Cd cd f) {φ : ℝ → ℝ → Phase → Phase} (hφ : TransportsReference T pad f φ)
    (a b D : ℝ) (ha : a∈Icc 0 T) (hb : b∈Icc a T) (hD : b-a≤D)
    (z : Phase) (t : ℝ) (ht : t∈Icc a b) : ‖(φ t b z).2-z.2‖≤Cd*D := by
  have hb' : b∈Icc a b := ⟨hb.1,le_rfl⟩
  have hw (v : ℝ) (hv : v∈Icc a b) : v∈paddedWindow T pad :=
    stop_padded hf ⟨ha.1.trans hv.1,hv.2.trans hb.2⟩
  have hVder (v : ℝ) (hv : v∈Icc a b) : HasDerivAt (fun s => (φ s b z).2) (E f v (φ v b z).1) v :=
    (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt v (hφ.1.deriv b (hw b hb') v (hw v hv) z)
  have hV (v : ℝ) (hv : v∈Icc a b) : ‖(φ v b z).2-z.2‖≤Cd*D := by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (f:=fun s => (φ s b z).2) (C:=Cd)
      (fun s hs => (hVder s hs).differentiableAt)
      (fun s hs => by rw [(hVder s hs).deriv];exact E_norm_le hf (hw s hs) _)
      (convex_Icc a b) hb' hv
    rw [hφ.1.self b (hw b hb') z,Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_left ((abs_le.mpr ⟨by linarith [hv.1],by linarith [hv.2,hb.1]⟩).trans hD) hf.C_pos.le)
  exact hV t ht

theorem encounter_pair_rho_continuous {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad Cd cd f) {φ : ℝ → ℝ → Phase → Phase} (hφ : TransportsReference T pad f φ)
    (a b ε : ℝ) (ha : a∈Icc 0 T) (hb : b∈Icc a T) (z z' : Phase) :
    ContinuousOn (fun t => max ε ‖(φ t b z).1-(φ t b z').1‖) (Icc a b) := by
  have hc (w : Phase) : ContinuousOn (fun t => (φ t b w).1) (Icc a b) :=
    continuous_fst.comp_continuousOn (hφ.1.joint_continuous.comp
      ((continuous_id.prodMk (continuous_const.prodMk continuous_const)).continuousOn)
      (fun t ht => ⟨stop_padded hf ⟨ha.1.trans ht.1,ht.2.trans hb.2⟩,stop_padded hf ⟨ha.1.trans hb.1,hb.2⟩,mem_univ _⟩))
  exact continuousOn_const.sup' ((hc z).sub (hc z')).norm

/-- Reference-only reciprocal-square dwelling bound from the common
co-moving time-gap estimate. Includes the small relative speed regime. -/
theorem encounter_pair_dwell {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad Cd cd f) {φ : ℝ → ℝ → Phase → Phase} (hφ : TransportsReference T pad f φ)
    (a b D ε r : ℝ) (ha : a∈Icc 0 T) (hb : b∈Icc a T) (hD : b-a≤D) (hDp : 0<D)
    (hr : 0<r) (hsmall : 4*Cd*D≤r/D) (z z' : Phase)
    (hmin : ∀ t∈Icc a b,r≤max ε ‖(φ t b z).1-(φ t b z').1‖) :
    (∫ t in Icc a b, (max ε ‖(φ t b z).1-(φ t b z').1‖)⁻¹^2) ≤
      16/(r*max ‖z.2-z'.2‖ (r/D)) := by
  let X := fun t : ℝ => (φ t b z).1-(φ t b z').1
  let W := fun t : ℝ => (φ t b z).2-(φ t b z').2
  let U := z.2-z'.2
  let u := max ‖U‖ (r/D)
  let ρ := fun t : ℝ => max ε ‖X t‖
  have hu : 0<u := (div_pos hr hDp).trans_le (le_max_right _ _)
  have hw (t : ℝ) (ht : t∈Icc a b) : t∈paddedWindow T pad :=
    stop_padded hf ⟨ha.1.trans ht.1,ht.2.trans hb.2⟩
  have hder (t : ℝ) (ht : t∈Icc a b) : HasDerivWithinAt X (W t) (Icc a b) t := by
    have h (w : Phase) : HasDerivAt (fun t => (φ t b w).1) (φ t b w).2 t :=
      (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t (hφ.1.deriv b (hw b ⟨hb.1,le_rfl⟩) t (hw t ht) w)
    exact ((h z).sub (h z')).hasDerivWithinAt
  have hvel (t : ℝ) (ht : t∈Icc a b) : ‖W t-U‖≤u/2 := by
    have h1 := encounter_velocity_change hf hφ a b D ha hb hD z t ht
    have h2 := encounter_velocity_change hf hφ a b D ha hb hD z' t ht
    have he : W t-U=(φ t b z).2-z.2-((φ t b z').2-z'.2) := by unfold W U;abel
    rw [he]
    refine (norm_sub_le _ _).trans ?_
    have h := le_max_right ‖U‖ (r/D)
    change r/D≤u at h
    linarith
  have hgap := StepRest.time_gap_from_velocity a b D r ε hDp hr hD X W U hder hvel hmin
  have hc : ContinuousOn ρ (Icc a b) := encounter_pair_rho_continuous hf hφ a b ε ha hb z z'
  let ρc := fun t : ℝ => ρ (max a (min t b))
  have hmem (t : ℝ) : max a (min t b) ∈ Icc a b := ⟨le_max_left _ _, max_le hb.1 (min_le_right _ _)⟩
  have hcont : Continuous ρc := hc.comp_continuous (continuous_const.max (continuous_id.min continuous_const)) hmem
  have heq (t : ℝ) (ht : t∈Icc a b) : ρc t=ρ t := by simp [ρc,min_eq_left ht.2,max_eq_right ht.1]
  have hbound := StepRest.dwell_inverse_square a b u 2 r hu (by norm_num) hr ρc hcont.measurable
    (fun t ht => by rw [heq t ht];exact hmin t ht)
    (fun t ht v hv => by rw [heq t ht,heq v hv];exact hgap t ht v hv)
  have hi : IntegrableOn (fun t => (ρ t)⁻¹^2) (Icc a b) :=
    ((hc.inv₀ fun t ht => (hr.trans_le (hmin t ht)).ne').pow 2).integrableOn_Icc
  change (∫ t in Icc a b,(ρ t)⁻¹^2)≤16/(r*u)
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0≤16/(r*u))).1
  rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun t => sq_nonneg _)]
  refine le_trans (le_of_eq ?_) (hbound.trans_eq (by norm_num))
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=a) (b:=b))] with t ht
  rw [heq t ht, Real.rpow_neg (hr.le.trans (hmin t ht)), Real.rpow_ofNat,inv_pow]

end RepulsiveChaos.RestartRest
