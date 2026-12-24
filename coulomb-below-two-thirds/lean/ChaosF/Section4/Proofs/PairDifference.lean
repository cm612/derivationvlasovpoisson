module
public import ChaosF.Section4.Proofs.PairEnvelopeIntegral
public import ChaosF.Section4.Proofs.PointwiseContinuity

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset

set_option maxHeartbeats 650000 in
/-- The exact frozen near-pair statement, now uniform in ζ through
the cutoff derivative bound in Env.Good. -/
theorem pair_difference_proof (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf Cl : ℝ) (ml : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.Inner → I.InTime T → ∀ Z : ℝ → Config N, E.Solution Z → ∀ back, ∀ S₀ : Finset (Fin N),
      I.Prices E back (Cl * logScale N ^ ml) S₀ (Z (I.from' back)) → ∀ i ∈ S₀, ∀ j ∈ S₀, i ≠ j → I.near E back (Z (I.from' back) i) (Z (I.from' back) j) → ∀ Δ : ℝ, 0 ≤ Δ → Δ ≤ 1 / 2 →
        (∀ u ∈ Icc I.a I.b, ‖((Z u i).1 - (Z u j).1) - ((I.ref E Z back u i).1 - (I.ref E Z back u j).1)‖ ≤ Δ * max (E.ε N) ‖(I.ref E Z back u i).1 - (I.ref E Z back u j).1‖) →
          ∀ K ∈ ({E.K N, nearK E χ N} : Set (Pos → Pos)), I.fdiff E Z K back i j ≤ C * logScale N ^ m * (I.pb E back (Z (I.from' back) i) (Z (I.from' back) j) * Δ) := by
  obtain ⟨L,hL,hKernel⟩ := pair_kernel_secant hχ
  by_cases hCf : 0<Cf
  swap
  · refine ⟨1,one_pos,0,2,?_⟩
    intro E hE
    exact False.elim (hCf hE.data.C_pos)
  obtain ⟨N₀,hScales⟩ := pair_inner_scales Cf hCf
  refine ⟨56*L*(1+Cf),by positivity,0,N₀,?_⟩
  intro E hE hET N hN h2 I hI ht Z hZ back S₀ hPrices i hi j hj hij hnear Δ hΔ hΔ1 hDisp K hK
  have ht' : I.InTime E.T := by rw [hET]; exact ht
  obtain ⟨hh,hh1,hsm1,hsm2,hε,hR,hfastscale⟩ := hScales N hN h2 E.β hE.beta
  let z := Z (I.from' back) i
  let z' := Z (I.from' back) j
  let X := fun s=>(I.path E back s z).1-(I.path E back s z').1
  let V := fun s=>(I.path E back s z).2-(I.path E back s z').2
  let Y := fun t=>(Z t i).1-(Z t j).1
  let ρ := fun t=>max (E.ε N) ‖X t‖
  let r := I.pr E back z z'
  let u := I.pu E back z z'
  let q := charge N
  let ε := E.ε N
  have hq : 0<q := by unfold q charge; positivity
  have hp : 0<likelihoodScale N := by unfold likelihoodScale; positivity
  obtain ⟨hr,hεr,hu,hρ,hMin,⟨t₀,ht₀,heq,hGap⟩,hXd,hVc,hClose⟩ :=
    pair_reference_geometry I E hE ht' h2 (by rw [hI.1]; exact hh) (by rw [hI.1]; exact hh1)
      (by rw [hI.1]; exact hsm1) (by rw [hI.1]; exact hsm2) back z z'
  have hFast : r≤2*ε → u=‖z.2-z'.2‖ := by
    intro hn
    have hprice := hPrices.max₁ i hi j hj hij hnear
    change (q/(r*u))^2/u≤I.h/likelihoodScale N at hprice
    exact pair_fast_core hr (by rw [hI.1]; exact hh) hε hp hq hn rfl hprice (by rw [hI.1]; exact hfastscale)
  have hFar := pair_far_integral ht.order ht₀ r u hr hu ρ hρ hMin hGap
  obtain ⟨G,hG,hGn,hGi,hGa⟩ := pair_envelope_integral ht.order ε r u hε hr hu X V (z.2-z'.2) hXd hVc hClose hMin hFast
  have hDc (t : ℝ) (ht' : t∈Icc I.a I.b) : ‖Y t-X t‖≤Δ*max ε ‖X t‖ := hDisp t ht'
  have hK' : K∈({coreForce E.ζ ε,radialForce χ (coreForce E.ζ ε) (scTau N)}:Set (Pos→Pos)) := hK
  have hKc : Continuous K := by
    have hc := pointwise_core_cont hE.cut hε
    rcases hK with he|he
    · subst K; exact hc
    · have he' : K=nearK E χ N := by simpa using he
      subst K
      unfold nearK radialForce
      exact ((hχ.smooth.continuous.comp (continuous_norm.div_const _)).smul hc)
  have hZc : Continuous Z := continuous_iff_continuousAt.2 fun t=>(hZ.2 t).continuousAt
  have hYc : Continuous Y := ((continuous_apply i).comp hZc).fst.sub (((continuous_apply j).comp hZc).fst)
  have hXc : ContinuousOn X (Icc I.a I.b) := fun t ht=>(hXd t ht).continuousAt.continuousWithinAt
  let f := fun t=>q*‖K (Y t)-K (X t)‖
  have hf : IntervalIntegrable f volume I.a I.b :=
    (continuousOn_const.mul (((hKc.comp hYc).continuousOn.sub (hKc.comp_continuousOn hXc)).norm)).intervalIntegrable_of_Icc ht.order
  have hρI : IntervalIntegrable (fun t=>(ρ t^2)⁻¹) volume I.a I.b :=
    (ContinuousOn.inv₀ (hρ.pow 2) (fun t ht=>pow_ne_zero _ (hr.trans_le (hMin t ht)).ne')).intervalIntegrable_of_Icc ht.order
  let D := q*(L*(1+Cf)*Δ)
  have hD : 0≤D := by unfold D; positivity
  have hb : ∀ᵐ t ∂volume.restrict (Ioc I.a I.b), f t≤D*((ρ t^2)⁻¹+G t) := by
    filter_upwards [hGa,ae_restrict_mem measurableSet_Ioc] with t htG htm
    have htm' := Ioc_subset_Icc_self htm
    have hh := hKernel Cf hCf.le E.ζ hE.cut hE.core ε (scTau N) hε hR (Y t) (X t) htG.1 Δ hΔ hΔ1 (hDc t htm') K hK'
    have he : (if ‖X t‖≤2*ε then ε⁻¹^2*Real.sqrt (ε/‖X t‖) else (‖X t‖^2)⁻¹)≤(ρ t^2)⁻¹+G t := by
      split_ifs with h
      · exact (htG.2 h).trans (le_add_of_nonneg_left (inv_nonneg.mpr (sq_nonneg _)))
      · have hrho : ρ t=‖X t‖ := max_eq_right (by have hε' : 0<ε := hε; linarith [lt_of_not_ge h])
        rw [hrho]
        exact le_add_of_nonneg_right (hGn t htm')
    calc
      _ ≤ q*(L*(1+Cf)*Δ*(if ‖X t‖≤2*ε then ε⁻¹^2*Real.sqrt (ε/‖X t‖) else (‖X t‖^2)⁻¹)) := mul_le_mul_of_nonneg_left hh hq.le
      _ = D*(if ‖X t‖≤2*ε then ε⁻¹^2*Real.sqrt (ε/‖X t‖) else (‖X t‖^2)⁻¹) := by unfold D; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he hD
  have hInt : (∫ t in I.a..I.b,f t)≤∫ t in I.a..I.b,D*((ρ t^2)⁻¹+G t) := by
    rw [intervalIntegral.integral_of_le ht.order,intervalIntegral.integral_of_le ht.order]
    exact setIntegral_mono_ae_restrict hf.1 ((hρI.add hG).const_mul D).1 hb
  change (∫ t in I.a..I.b,f t)≤56*L*(1+Cf)*logScale N^0*(q/(r*u)*Δ)
  rw [pow_zero,mul_one]
  calc
    _ ≤ _ := hInt
    _ = D*((∫ t in I.a..I.b,(ρ t^2)⁻¹)+(∫ t in I.a..I.b,G t)) := by rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hρI hG]
    _ ≤ D*(32/(r*u)+24/(r*u)) := mul_le_mul_of_nonneg_left (add_le_add hFar hGi) hD
    _ = _ := by unfold D; ring

end ChaosF.Proofs
