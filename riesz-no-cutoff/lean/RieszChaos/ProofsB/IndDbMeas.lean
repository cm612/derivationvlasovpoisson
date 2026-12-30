module

public import RieszChaos.ProofsB.IndDT01
public import RieszChaos.ProofsB.IndDSplit

@[expose] public section

/-!
# Measurability of the building blocks of the residual bounds (`IndDb`, task 6)

* `inddb_fderiv_meas`: `(z, z') ↦ ∂_z p_r(z,z')` is a measurable map into `Phase →L ℝ`
  (from joint continuity of `shlP`, via `measurable_fderiv_with_param`).
* `inddb_ind_g_apply_meas`: `(z, z', v) ↦ g(z,z')(v)` is measurable.
* `inddb_shlGrad_meas`: `(z, z') ↦ shlGrad z z'` is measurable.
* `inddb_conv_meas`: `x ↦ ∫ G(x - pos w) dμ(w)` is measurable for measurable `G`.
* `inddb_rieszField_meas`, `inddb_ind_kin_meas`, `inddb_ind_kout_meas`: the field and the centred
  kernels are measurable.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped InnerProduct InnerProductSpace ENNReal

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

/-- Generic: the velocity-gradient map `(z, z') ↦ ∂_z P(·, z')` into `Phase →L ℝ`. -/
theorem inddb_fderiv_gen {P : Phase → Phase → ℝ} (hc : Continuous (fun q : Phase × Phase => P q.1 q.2)) :
    Measurable (fun q : Phase × Phase => fderiv ℝ (fun y : Phase => P y q.2) q.1) := by
  have hc' : Continuous (Function.uncurry fun (z' : Phase) (y : Phase) => P y z') :=
    hc.comp continuous_swap
  exact (measurable_fderiv_with_param ℝ hc').comp measurable_swap

/-- Generic: `(z, z', v) ↦ ∂_z P(·, z')(0, v)` is measurable. -/
theorem inddb_fderiv_apply_gen {P : Phase → Phase → ℝ}
    (hc : Continuous (fun q : Phase × Phase => P q.1 q.2)) :
    Measurable (fun p : (Phase × Phase) × Pos =>
      fderiv ℝ (fun y : Phase => P y p.1.2) p.1.1 ((0 : Pos), p.2)) := by
  have hH := inddb_fderiv_gen hc
  have hev : Continuous (fun x : (Phase →L[ℝ] ℝ) × Phase => x.1 x.2) :=
    isBoundedBilinearMap_apply.continuous
  have hpt : Measurable (fun p : (Phase × Phase) × Pos => ((0 : Pos), p.2)) :=
    measurable_const.prodMk measurable_snd
  exact hev.measurable.comp ((hH.comp measurable_fst).prodMk hpt)

/-- Generic: `q ↦ ∂_{x} P(position z, ·)` at the velocity of `z`, as a map into `Pos →L ℝ`. -/
theorem inddb_shl_partial_gen {P : Phase → Phase → ℝ}
    (hc : Continuous (fun q : Phase × Phase => P q.1 q.2)) :
    Measurable (fun q : Phase × Phase =>
      fderiv ℝ (fun w : Pos => P (position q.1, w) q.2) (velocity q.1)) := by
  have hc' : Continuous (Function.uncurry fun (p : Phase × Phase) (w : Pos) =>
      P (position p.1, w) p.2) := by
    have hφ : Continuous (fun t : (Phase × Phase) × Pos => ((t.1.1.1, t.2), t.1.2)) := by
      fun_prop
    exact hc.comp hφ
  have hK := measurable_fderiv_with_param ℝ hc'
  exact hK.comp (measurable_id.prodMk (measurable_snd.comp measurable_fst))

/-- The velocity gradient `(z, z') ↦ shlGrad z z'` is measurable. -/
theorem inddb_shlGrad_meas {α T h r : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {χ : ℝ → ℝ} {s : ℝ}
    (hG : Differentiable ℝ (fun q : Phase × Phase => shlP T h α χ r f Φ s q.1 q.2)) :
    Measurable (fun q : Phase × Phase => shlGrad T h α χ r f Φ s q.1 q.2) :=
  measurable_norm.comp (inddb_shl_partial_gen hG.continuous)

/-- Joint measurability of `(z, z', v) ↦ g(z, z')(v)`. -/
theorem inddb_ind_g_apply_meas {α T h r : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {χ : ℝ → ℝ} {s : ℝ}
    (hG : Differentiable ℝ (fun q : Phase × Phase => shlP T h α χ r f Φ s q.1 q.2)) :
    Measurable (fun p : (Phase × Phase) × Pos =>
      ind_g T h α χ r f Φ s p.1.1 p.1.2 p.2) :=
  inddb_fderiv_apply_gen hG.continuous

/-- Convolution-type integrals against the one-particle law are measurable in the position. -/
theorem inddb_conv_meas {f : ℝ → Phase → ℝ} {s : ℝ} [SFinite (vlasovMeasure f s)]
    {G : Pos → Pos} (hG : Measurable G) :
    Measurable (fun x : Pos => ∫ w : Phase, G (x - position w) ∂(vlasovMeasure f s)) := by
  have hmeas : Measurable (fun q : Pos × Phase => G (q.1 - position q.2)) :=
    hG.comp (measurable_fst.sub (measurable_fst.comp measurable_snd))
  exact (hmeas.stronglyMeasurable.integral_prod_right' (ν := vlasovMeasure f s)).measurable

/-- The Riesz field is measurable in the position (for `s` in the profile interval). -/
theorem inddb_rieszField_meas {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    Measurable (rieszField α f s) := by
  have := hbase.isProbabilityMeasure_vlasovMeasure hframe hs
  have hK : Measurable (fun x : Pos => ∫ w : Phase, rieszKernel α (x - position w)
      ∂(vlasovMeasure f s)) := inddb_conv_meas (indd_kernel_meas α)
  have heq : rieszField α f s = fun x : Pos => ∫ w : Phase, rieszKernel α (x - position w)
      ∂(vlasovMeasure f s) := funext (indd_marginal hα hbase hframe hs)
  rw [heq]
  exact hK

/-- The outer cut is measurable. -/
theorem inddb_Kout_meas (α b : ℝ) : Measurable (ind_Kout α b) :=
  (indd_kernel_meas α).sub (indd_Kin_meas α b)

/-- The centred inner kernel `(z, z'') ↦ ind_kin` is measurable. -/
theorem inddb_ind_kin_meas {f : ℝ → Phase → ℝ} {s : ℝ} [SFinite (vlasovMeasure f s)] (α b : ℝ) :
    Measurable (fun p : Phase × Phase => ind_kin α f b s p.1 p.2) := by
  have h1 : Measurable (fun p : Phase × Phase =>
      ind_Kin α b (position p.1 - position p.2)) :=
    (indd_Kin_meas α b).comp ((measurable_fst.comp measurable_fst).sub
      (measurable_fst.comp measurable_snd))
  have h2 : Measurable (fun p : Phase × Phase =>
      ∫ w : Phase, ind_Kin α b (position p.1 - position w) ∂(vlasovMeasure f s)) :=
    (inddb_conv_meas (indd_Kin_meas α b)).comp (measurable_fst.comp measurable_fst)
  exact h1.sub h2

/-- The centred outer kernel `(z, z'') ↦ ind_kout` is measurable. -/
theorem inddb_ind_kout_meas {f : ℝ → Phase → ℝ} {s : ℝ} [SFinite (vlasovMeasure f s)] (α b : ℝ) :
    Measurable (fun p : Phase × Phase => ind_kout α f b s p.1 p.2) := by
  have h1 : Measurable (fun p : Phase × Phase =>
      ind_Kout α b (position p.1 - position p.2)) :=
    (inddb_Kout_meas α b).comp ((measurable_fst.comp measurable_fst).sub
      (measurable_fst.comp measurable_snd))
  have h2 : Measurable (fun p : Phase × Phase =>
      ∫ w : Phase, ind_Kout α b (position p.1 - position w) ∂(vlasovMeasure f s)) :=
    (inddb_conv_meas (inddb_Kout_meas α b)).comp (measurable_fst.comp measurable_fst)
  exact h1.sub h2

end RieszChaos.ProofsB
