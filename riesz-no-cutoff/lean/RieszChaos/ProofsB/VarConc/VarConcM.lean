module

public import RieszChaos.ProofsB.VarConc.VarConcD

/-! # Helpers M: mass conservation of the Vlasov density (pointwise time derivative)

For `t` in the interior of `[0, T+1]` the classical Vlasov equation gives
`∂_t f(t,z) = - Df_t(z) (v, E_t(x))`. -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace RieszChaos.ProofsB

open RieszChaos

lemma conc_hasFDeriv_joint {T : ℝ} {f : ℝ → Phase → ℝ}
    (hC : ContDiffOn ℝ 1 (fun p : ℝ × Phase => f p.1 p.2) (profileTimeInterval T ×ˢ univ))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (T + 1)) (z : Phase) :
    HasFDerivAt (fun p : ℝ × Phase => f p.1 p.2) (fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (t, z))
      (t, z) := by
  have hU : profileTimeInterval T ×ˢ (univ : Set Phase) ∈ 𝓝 (t, z) := by
    apply prod_mem_nhds
    · exact Icc_mem_nhds ht.1 ht.2
    · exact univ_mem
  exact ((hC.contDiffAt hU).differentiableAt (by norm_num)).hasFDerivAt

/-- The time derivative of `t ↦ f t z` is the partial derivative of the joint map. -/
lemma conc_hasDerivAt_time {T : ℝ} {f : ℝ → Phase → ℝ}
    (hC : ContDiffOn ℝ 1 (fun p : ℝ × Phase => f p.1 p.2) (profileTimeInterval T ×ˢ univ))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (T + 1)) (z : Phase) :
    HasDerivAt (fun s : ℝ => f s z) (fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (t, z) (1, 0)) t := by
  have h := (conc_hasFDeriv_joint hC ht z).comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t z))
  exact h

/-- Spatial derivative of the time slice, expressed through the joint derivative. -/
lemma conc_fderiv_slice {T : ℝ} {f : ℝ → Phase → ℝ}
    (hC : ContDiffOn ℝ 1 (fun p : ℝ × Phase => f p.1 p.2) (profileTimeInterval T ×ˢ univ))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (T + 1)) (z : Phase) (w : Phase) :
    fderiv ℝ (f t) z w = fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (t, z) (0, w) := by
  have h := (conc_hasFDeriv_joint hC ht z).comp z
    ((hasFDerivAt_const t z).prodMk (hasFDerivAt_id z))
  have e : fderiv ℝ (f t) z = fderiv ℝ ((fun p : ℝ × Phase => f p.1 p.2) ∘ fun z' : Phase => (t, z')) z :=
    rfl
  rw [e, h.fderiv]
  simp

open scoped Real in
/-- The polynomial dominating function `(1 + ‖z‖)^(-8)`. -/
noncomputable def concDomB (z : Phase) : ℝ := (1 + ‖z‖) ^ (-(8 : ℝ))

lemma concDomB_nonneg (z : Phase) : 0 ≤ concDomB z := by
  unfold concDomB
  exact Real.rpow_nonneg (by positivity) _

lemma concDomB_integrable : Integrable concDomB (volume : Measure Phase) := by
  unfold concDomB
  have hdim : Module.finrank ℝ Phase = 6 := by
    simp [Phase, Pos, Module.finrank_prod, finrank_euclideanSpace]
  exact integrable_one_add_norm (μ := (volume : Measure Phase)) (r := 8) (by
    rw [hdim]; norm_num)

/-- Time derivative of the Vlasov density along the characteristic direction (TeX 88-90). -/
lemma conc_time_formula {T : ℝ} {f : ℝ → Phase → ℝ}
    (hC : ContDiffOn ℝ 1 (fun p : ℝ × Phase => f p.1 p.2) (profileTimeInterval T ×ˢ univ))
    (hEq : ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      fderivWithin ℝ (fun p : ℝ × Phase => f p.1 p.2) (profileTimeInterval T ×ˢ univ) (t, z)
        (1, (velocity z, rieszField 2 f t (position z))) = 0)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (T + 1)) (z : Phase) :
    fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (t, z) (1, 0)
      = -fderiv ℝ (f t) z (velocity z, rieszField 2 f t (position z)) := by
  have hU : profileTimeInterval T ×ˢ (univ : Set Phase) ∈ 𝓝 (t, z) := by
    apply prod_mem_nhds
    · exact Icc_mem_nhds ht.1 ht.2
    · exact univ_mem
  have h1 := hEq t (Ioo_subset_Icc_self ht) z
  rw [fderivWithin_of_mem_nhds hU] at h1
  have hsplit : ((1 : ℝ), (velocity z, rieszField 2 f t (position z)))
      = ((1 : ℝ), (0 : Phase)) + ((0 : ℝ), (velocity z, rieszField 2 f t (position z))) := by
    simp
  rw [hsplit, map_add] at h1
  rw [conc_fderiv_slice hC ht z]
  linarith

end RieszChaos.ProofsB
