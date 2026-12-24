module
public import ChaosF.Section5.Proofs.CoefAbsImpulse
public import ChaosF.Section5.Proofs.CoefScales

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory

/-- Reference paths with endpoint speed at most L² remain within
h(L²+Cf) of the endpoint throughout the nominal past interval. -/
theorem coef_endpoint_displacement {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    {h b : ℝ} (hh : 0<h) (hh1 : h≤1) (hbp : b∈paddedWindow E.T pad) (hsp : b-h∈paddedWindow E.T pad)
    (z : Phase) (u : ℝ) (hu : u∈Icc (b-h) b) :
    ‖(E.φ u b z).1-z.1‖≤h*(‖z.2‖+Cf) := by
  let X := fun t=>(E.φ t b z).1
  let V := fun t=>(E.φ t b z).2
  have hW : Icc (b-h) b⊆paddedWindow E.T pad := fun _ ht=>(ordConnected_Ioo).out hsp hbp ht
  have hX (t : ℝ) (ht : t∈Icc (b-h) b) : HasDerivAt X (V t) t :=
    (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t (hE.flow.deriv b hbp t (hW ht) z)
  have hV (t : ℝ) (ht : t∈Icc (b-h) b) : HasDerivAt V (ChaosF.E E.f t (X t)) t :=
    (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t (hE.flow.deriv b hbp t (hW ht) z)
  have hF (t : ℝ) (ht : t∈Icc (b-h) b) : ‖ChaosF.E E.f t (X t)‖≤Cf := by
    have he := hE.data.field_score_derivatives t (hW ht) (E.φ t b z) 0 (by omega)
    rw [norm_iteratedFDeriv_zero,norm_iteratedFDeriv_zero] at he
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans he
  have hb : b∈Icc (b-h) b := ⟨by linarith,le_rfl⟩
  have hVb : V b=z.2 := by unfold V; rw [hE.flow.self b hbp]
  have hXb : X b=z.1 := by unfold X; rw [hE.flow.self b hbp]
  have hvbound (t : ℝ) (ht : t∈Icc (b-h) b) : ‖V t‖≤‖z.2‖+Cf := by
    have h := (convex_Icc (b-h) b).norm_image_sub_le_of_norm_hasDerivWithin_le (fun v hv=>(hV v hv).hasDerivWithinAt) hF hb ht
    rw [hVb,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr ht.2)] at h
    have hh' := mul_le_mul_of_nonneg_left (show -(t-b)≤1 by linarith [ht.1]) hE.data.C_pos.le
    linarith [norm_sub_norm_le (V t) z.2]
  have he := (convex_Icc (b-h) b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht=>(hX t ht).hasDerivWithinAt) hvbound hb hu
  rw [hXb,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hu.2)] at he
  have hnorm : -(u-b)≤h := by linarith [hu.1]
  exact he.trans ((mul_le_mul_of_nonneg_left hnorm (add_nonneg (norm_nonneg _) hE.data.C_pos.le)).trans_eq (by ring))

/-- Large absolute envelope implies spatial proximity when both
endpoint speeds are bounded. -/
theorem coef_abs_far {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    {N : ℕ} (hN : 2≤N) (hε : 0<E.ε N)
    {h b : ℝ} (hh : 0<h) (hh1 : h≤1) (hbp : b∈paddedWindow E.T pad) (hsp : b-h∈paddedWindow E.T pad)
    (z z' : Phase) (hz : ‖z.2‖≤logScale N^2) (hz' : ‖z'.2‖≤logScale N^2)
    (hfar : 4*(1+Cf)*logScale N^2*h<‖z.1-z'.1‖) :
    coefAbsImpulse E N Cf h b z z'≤(1+2*Cf)*charge N/h := by
  have hq : 0≤charge N := by unfold charge; positivity
  have hL : 1≤logScale N := mid_logScale_one_le N hN
  have hL2 : 1≤logScale N^2 := one_le_pow₀ hL
  have hf (u : ℝ) (hu : u∈Icc (b-h) b) : h≤‖(E.φ u b z).1-(E.φ u b z').1‖ := by
    have h1 := coef_endpoint_displacement hE hh hh1 hbp hsp z u hu
    have h2 := coef_endpoint_displacement hE hh hh1 hbp hsp z' u hu
    have hh' : ‖z.1-z'.1‖≤‖(E.φ u b z).1-(E.φ u b z').1‖+‖(E.φ u b z).1-z.1‖+‖(E.φ u b z').1-z'.1‖ := by
      have he : z.1-z'.1=((E.φ u b z).1-(E.φ u b z').1)-((E.φ u b z).1-z.1)+((E.φ u b z').1-z'.1) := by abel
      rw [he]
      exact (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    have h3 := mul_le_mul_of_nonneg_right hL2 hE.data.C_pos.le
    have h4 := mul_le_mul_of_nonneg_right hL2 hh.le
    have h5 := mul_le_mul_of_nonneg_right h3 hh.le
    have hzz : ‖(E.φ u b z).1-z.1‖≤h*(logScale N^2+Cf) := h1.trans (mul_le_mul_of_nonneg_left (add_le_add hz le_rfl) hh.le)
    have hzz' : ‖(E.φ u b z').1-z'.1‖≤h*(logScale N^2+Cf) := h2.trans (mul_le_mul_of_nonneg_left (add_le_add hz' le_rfl) hh.le)
    have h5' := mul_le_mul_of_nonneg_right h3 hh.le
    have hLh : h ≤ logScale N^2*h := by simpa using h4
    have hCLh : Cf*h ≤ logScale N^2*Cf*h := by simpa using h5'
    have hCpos : 0≤logScale N^2*Cf*h := by positivity [hE.data.C_pos.le]
    have he : 2*h*(logScale N^2+Cf)+h ≤ 4*(1+Cf)*logScale N^2*h := by
      ring_nf at hLh hCLh hCpos ⊢
      linarith
    linarith only [hfar,hh',hzz,hzz',he]
  have hc (w : Phase) : ContinuousOn (fun u=>E.φ u b w) (Icc (b-h) b) :=
    fun u hu=>(hE.flow.deriv b hbp u ((ordConnected_Ioo).out hsp hbp hu) w).continuousAt.continuousWithinAt
  have hK := pointwise_core_cont hE.cut hε
  have hKc := (hK.comp_continuousOn ((hc z).fst.sub (hc z').fst)).norm
  have hInt : (∫ u in (b-h)..b,‖E.K N ((E.φ u b z).1-(E.φ u b z').1)‖)≤h⁻¹ := by
    calc
      _ ≤ ∫ _ in (b-h)..b,(h^2)⁻¹ := intervalIntegral.integral_mono_on (by linarith) (hKc.intervalIntegrable_of_Icc (by linarith)) intervalIntegrable_const
        (fun u hu=>(xt_coreForce_norm hE.cut hε _).trans (inv_anti₀ (pow_pos hh 2) (pow_le_pow_left₀ hh.le (hf u hu) 2)))
      _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul]; field_simp [hh.ne'] <;> ring
  unfold coefAbsImpulse
  have hh' : h≤h⁻¹ := by rw [inv_eq_one_div]; apply (le_div_iff₀ hh).2; nlinarith
  calc
    _ ≤ charge N*h⁻¹+2*Cf*charge N*h := add_le_add_left (mul_le_mul_of_nonneg_left hInt hq) _
    _ ≤ charge N*h⁻¹+2*Cf*charge N*h⁻¹ := add_le_add_right (mul_le_mul_of_nonneg_left hh' (show 0≤2*Cf*charge N by positivity [hE.data.C_pos.le])) _
    _ = _ := by ring

end ChaosF.Proofs
