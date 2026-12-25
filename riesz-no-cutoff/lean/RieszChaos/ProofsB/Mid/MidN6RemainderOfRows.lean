module
public import RieszChaos.ProofsB.Mid.MidN6QuadCoeff
public import RieszChaos.ProofsB.Mid.MidN6GroupedLinear
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set Finset
open scoped ENNReal InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
/-- Full four-label quadratic remainder for any impulse and force
with the exact physical rows, in the genuine product law. -/
theorem mid_N6_remainder_of_rows {μ : Measure Phase} [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 0<N) (p : Fin 4→Fin N) (hp : Function.Injective p) (sourceJ : Bool)
    (A F : Phase→Phase→Pos) (hAm : Measurable (Function.uncurry A))
    (hFm : Measurable (Function.uncurry F)) {R E : ℝ} (hR : 0≤R) (hE : 0≤E)
    (hArI : ∀ i,Integrable (fun k=>‖A i k‖^2) μ)
    (hAr : ∀ i, ∫ k,‖A i k‖^2 ∂μ≤R^2)
    (hFr : ∀ i, ∫⁻ m,ENNReal.ofReal ‖F i m‖ ∂μ≤ENNReal.ofReal E)
    (g : Phase→Phase→Pos) (hgm : Measurable (Function.uncurry g))
    (hgd : ∀ x : Pos,∀ j,ContDiff ℝ 2 (fun v : Pos=>g (x,v) j))
    (hDgm : Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>g (q.1.1,v) q.2) q.1.2))
    (hD2gm : Measurable (fun q : Phase×Phase=>fderiv ℝ (fderiv ℝ (fun v : Pos=>g (q.1.1,v) q.2)) q.1.2))
    {K M : ℝ} (hK : 0≤K) (hM : 0≤M)
    (hDb : ∀ i j : Phase,‖fderiv ℝ (fderiv ℝ (fun v : Pos=>g (i.1,v) j)) i.2‖≤K)
    (hDr : ∀ i : Phase,∫⁻ j,ENNReal.ofReal ‖fderiv ℝ (fderiv ℝ (fun v : Pos=>g (i.1,v) j)) i.2‖ ∂μ≤ENNReal.ofReal M) :
    let Rem (i k j : Phase) := g (i.1,i.2+(N:ℝ)⁻¹•A i k) j-g i j-
      fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2 ((N:ℝ)⁻¹•A i k)
    (∫⁻ Z : Config N,ENNReal.ofReal |⟪Rem (Z (p 0)) (Z (p 1)) (Z (p 2)),F (if sourceJ then Z (p 2) else Z (p 0)) (Z (p 3))⟫_ℝ|
      ∂(Measure.pi fun _ : Fin N=>μ))≤ENNReal.ofReal (E*M*R^2/(N:ℝ)^2) := by
  intro Rem
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  let t (i k : Phase) := (N:ℝ)⁻¹•A i k
  have htm : Measurable (Function.uncurry t) := (measurable_const (a:=(N:ℝ)⁻¹)).smul hAm
  have hmap1 : Measurable (fun q : Phase×Phase×Phase=>(q.1,q.2.1)) := measurable_fst.prodMk measurable_snd.fst
  have hmap2 : Measurable (fun q : Phase×Phase×Phase=>(q.1,q.2.2)) := measurable_fst.prodMk measurable_snd.snd
  have ht3 : Measurable (fun q : Phase×Phase×Phase=>t q.1 q.2.1) := htm.comp hmap1
  have hshift : Measurable (fun q : Phase×Phase×Phase=>((q.1.1,q.1.2+t q.1 q.2.1),q.2.2)) :=
    (measurable_fst.fst.prodMk (measurable_fst.snd.add ht3)).prodMk measurable_snd.snd
  have hRem : Measurable (fun q : Phase×Phase×Phase=>Rem q.1 q.2.1 q.2.2) := by
    have h1 : Measurable (fun q : Phase×Phase×Phase=>g (q.1.1,q.1.2+t q.1 q.2.1) q.2.2) := hgm.comp hshift
    have h2 : Measurable (fun q : Phase×Phase×Phase=>g q.1 q.2.2) := hgm.comp hmap2
    have h3' : Measurable (fun q : Phase×Phase×Phase=>fderiv ℝ (fun v : Pos=>g (q.1.1,v) q.2.2) q.1.2) := hDgm.comp hmap2
    have h3 : Measurable (fun q : Phase×Phase×Phase=>(fderiv ℝ (fun v : Pos=>g (q.1.1,v) q.2.2) q.1.2) (t q.1 q.2.1)) := (continuous_fst.clm_apply continuous_snd).measurable.comp (h3'.prodMk ht3)
    exact (h1.sub h2).sub h3
  have hrow (i k : Phase) : ∫⁻ j,ENNReal.ofReal ‖Rem i k j‖ ∂μ≤ENNReal.ofReal (‖t i k‖^2)*ENNReal.ofReal M := by
    have hm : Measurable (fun q : ℝ×Phase=>fderiv ℝ (fderiv ℝ (fun w : Pos=>g (i.1,w) q.2)) (i.2+q.1•t i k)) := by
      have hmap : Measurable (fun q : ℝ×Phase=>((i.1,i.2+q.1•t i k),q.2)) :=
        (measurable_const.prodMk (measurable_const.add (measurable_fst.smul measurable_const))).prodMk measurable_snd
      exact hD2gm.comp hmap
    rw [←ENNReal.ofReal_mul (sq_nonneg _)]
    exact mid_N6_remainder_row g i.1 i.2 (t i k) (hgd i.1) hm hK hM (fun w j=>hDb (i.1,w) j) (fun w=>hDr (i.1,w))
  have htr (i : Phase) : ∫⁻ k,ENNReal.ofReal (‖t i k‖^2) ∂μ≤ENNReal.ofReal (R^2/(N:ℝ)^2) := by
    have he' (k : Phase) : ‖t i k‖^2=‖A i k‖^2/(N:ℝ)^2 := by unfold t; rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤(N:ℝ)⁻¹)]; field_simp
    simp_rw [he']
    rw [←ofReal_integral_eq_lintegral_ofReal ((hArI i).div_const _) (ae_of_all _ fun _=>by positivity),integral_div]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hAr i) (by positivity))
  have HX := mid_N6_quad_coeff (μ:=μ) p hp sourceJ
    (fun i k j=>ENNReal.ofReal ‖Rem i k j‖) (fun i m=>ENNReal.ofReal ‖F i m‖) (fun i k=>ENNReal.ofReal (‖t i k‖^2))
    hRem.norm.ennreal_ofReal hFm.norm.ennreal_ofReal (htm.norm.pow_const 2).ennreal_ofReal
    (ENNReal.ofReal M) (ENNReal.ofReal E) (ENNReal.ofReal (R^2/(N:ℝ)^2)) hrow hFr htr
  refine (lintegral_mono (fun Z=>?_)).trans (HX.trans_eq ?_)
  · rw [←ENNReal.ofReal_mul (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (abs_real_inner_le_norm _ _)
  · rw [←ENNReal.ofReal_mul (by positivity : 0≤R^2/(N:ℝ)^2),←ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
end RieszChaos.ProofsB
