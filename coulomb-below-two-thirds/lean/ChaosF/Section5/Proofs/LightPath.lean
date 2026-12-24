module
public import ChaosF.Section5.Proofs.CoefNearImpulse
public import ChaosF.Section5.Proofs.LightGrid

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical

/-- Spatial Lipschitz control on the nominal interval with the
actual endpoint speed. This also applies to fast source paths. -/
theorem light_path_lipschitz {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    {h b : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    (hb : b∈paddedWindow E.T pad) (hc : b-h∈paddedWindow E.T pad)
    (z : Phase) (u v : ℝ) (hu : u∈Icc (b-h) b) (hv : v∈Icc (b-h) b) :
    ‖(E.φ u b z).1-(E.φ v b z).1‖ ≤ (‖z.2‖+Cf)*|u-v| := by
  let X := fun t=>(E.φ t b z).1
  let V := fun t=>(E.φ t b z).2
  have hW : Icc (b-h) b⊆paddedWindow E.T pad := fun _ ht=>(ordConnected_Ioo).out hc hb ht
  have hX (t : ℝ) (ht : t∈Icc (b-h) b) : HasDerivAt X (V t) t :=
    (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t (hE.flow.deriv b hb t (hW ht) z)
  have hV (t : ℝ) (ht : t∈Icc (b-h) b) : HasDerivAt V (ChaosF.E E.f t (X t)) t :=
    (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t (hE.flow.deriv b hb t (hW ht) z)
  have hF (t : ℝ) (ht : t∈Icc (b-h) b) : ‖ChaosF.E E.f t (X t)‖ ≤ Cf := by
    have he := hE.data.field_score_derivatives t (hW ht) (E.φ t b z) 0 (by omega)
    rw [norm_iteratedFDeriv_zero,norm_iteratedFDeriv_zero] at he
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans he
  have hbb : b∈Icc (b-h) b := ⟨by linarith,le_rfl⟩
  have hVb : V b=z.2 := by unfold V; rw [hE.flow.self b hb]
  have hvbound (t : ℝ) (ht : t∈Icc (b-h) b) : ‖V t‖ ≤ ‖z.2‖+Cf := by
    have h := (convex_Icc (b-h) b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun v hv=>(hV v hv).hasDerivWithinAt) hF hbb ht
    rw [hVb,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr ht.2)] at h
    have hh' := mul_le_mul_of_nonneg_left (show -(t-b) ≤ 1 by linarith [ht.1]) hE.data.C_pos.le
    linarith [norm_sub_norm_le (V t) z.2]
  have he := (convex_Icc (b-h) b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht=>(hX t ht).hasDerivWithinAt) hvbound hv hu
  simpa [Real.norm_eq_abs,X] using he

/-- Slow terminal paths cannot interact through the near cut
unless their endpoint positions are within O(L² h). -/
theorem light_near_local {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    {N : ℕ} (hN : 2 ≤ N) {h b : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    (hb : b∈paddedWindow E.T pad) (hc : b-h∈paddedWindow E.T pad)
    (z z' : Phase) (hz : ‖z.2‖ ≤ logScale N^2) (hz' : ‖z'.2‖ ≤ logScale N^2)
    (u : ℝ) (hu : u∈Icc (b-h) b)
    (hclose : ‖(E.φ u b z).1-(E.φ u b z').1‖ ≤ 2*h) :
    ‖z.1-z'.1‖ ≤ 4*(1+Cf)*logScale N^2*h := by
  have hL := mid_logScale_one_le N hN
  have hL2 : 1 ≤ logScale N^2 := one_le_pow₀ hL
  have h1 := coef_endpoint_displacement hE hh hh1 hb hc z u hu
  have h2 := coef_endpoint_displacement hE hh hh1 hb hc z' u hu
  have he : z.1-z'.1=((E.φ u b z).1-(E.φ u b z').1)-((E.φ u b z).1-z.1)+((E.φ u b z').1-z'.1) := by abel
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
  have hzh := mul_le_mul_of_nonneg_left hz hh.le
  have hzh' := mul_le_mul_of_nonneg_left hz' hh.le
  have hhL := mul_le_mul_of_nonneg_right hL2 hh.le
  have hCfL := mul_le_mul_of_nonneg_right hL2 hE.data.C_pos.le
  have hCfLh := mul_le_mul_of_nonneg_right hCfL hh.le
  nlinarith only [hclose,h1,h2,hzh,hzh',hhL,hCfLh,show 0 ≤ Cf*logScale N^2*h by positivity [hE.data.C_pos.le]]

end ChaosF.Proofs
