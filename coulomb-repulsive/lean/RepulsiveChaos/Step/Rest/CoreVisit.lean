module
public import RepulsiveChaos.Step.Rest.ReferenceDwell

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

/-- The price condition excludes slow sub-core visits. This is the
essential additional observation in the paper after (I:self). -/
theorem core_visit_fast (δ T pad Cdata cdata Cgeom : ℝ) (Kgeom : ℕ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ s : PhysicalStep N, s.Valid T pad Cdata cdata → s.δ=δ →
    ∀ S : Finset (Fin N), ∀ back : Bool, EdgePrices s S back Cgeom Kgeom →
    ∀ e ∈ internalEdges s S, edgeRadius s back e ≤ 2*coreRadius δ N →
    8*coreRadius δ N/spacingD N < edgeSpeed s back e := by
  have hexp : 0 < (5/6-41*δ/8:ℝ) := by linarith
  have he := (tendsto_rpow_atTop hexp).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (he.eventually_gt_atTop (2048:ℝ))
  refine ⟨max N₀ 2,?_⟩
  intro N hN s hs hδs S back hP e he hr
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hp : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hD : 0 < spacingD N := by unfold spacingD; positivity
  have hq : 0 < charge N := by unfold charge; positivity
  have hcore : 0 < coreRadius δ N := by unfold coreRadius; positivity
  have hlik : 0 < likelihoodScale δ N := by unfold likelihoodScale; positivity
  have hExt := step_extrema_facts T pad Cdata cdata s hs back e (internalEdges_mem s S he).2.2.1.ne
  have hrp : 0 < edgeRadius s back e := hcore.trans_le (hδs ▸ hExt.2.1)
  have hu := hExt.2.2.1
  by_contra! hslow
  have hprice := hP.2.1 e he
  rw [hδs] at hprice
  unfold edgeImpulse at hprice
  have hprice' : (charge N)^2 * likelihoodScale δ N ≤
      spacingD N*(edgeRadius s back e)^2*(edgeSpeed s back e)^3 := by
    field_simp [(hrp.ne'),hu.ne',hlik.ne'] at hprice
    linarith [hprice]
  have hbound : spacingD N*(edgeRadius s back e)^2*(edgeSpeed s back e)^3 ≤
      spacingD N*(2*coreRadius δ N)^2*(8*coreRadius δ N/spacingD N)^3 :=
    mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrp.le hr _) hD.le)
      (pow_le_pow_left₀ hu.le hslow _) (by positivity) (by positivity)
  have hineq := hprice'.trans hbound
  have hx : (charge N)^2 * likelihoodScale δ N * (spacingD N)^2 / (coreRadius δ N)^5 ≤ 2048 := by
    apply (div_le_iff₀ (by positivity : 0 < (coreRadius δ N)^5)).2
    have hmul := mul_le_mul_of_nonneg_right hineq (sq_nonneg (spacingD N))
    convert hmul using 1 <;> field_simp [hD.ne'] <;> ring
  have hpower : (charge N)^2 * likelihoodScale δ N * (spacingD N)^2 / (coreRadius δ N)^5 =
      (N:ℝ)^(5/6-41*δ/8:ℝ) := by
    unfold charge likelihoodScale spacingD coreRadius
    rw [← Real.rpow_neg_one,← Real.rpow_mul_natCast hp.le,← Real.rpow_mul_natCast hp.le,← Real.rpow_mul_natCast hp.le,
      ← Real.rpow_add hp,← Real.rpow_add hp,← Real.rpow_sub hp]
    congr 1; ring
  rw [hpower] at hx
  exact (not_lt_of_ge hx) (hN₀ N ((le_max_left _ _).trans hN))

/-- Unclamped projection estimate, essential at radii smaller than core. -/
theorem unclamped_gap (a b : ℝ) (X W : ℝ → Pos) (U : Pos) (hu : 0 < ‖U‖)
    (hZ : ∀ t ∈ Icc a b, HasDerivWithinAt X (W t) (Icc a b) t)
    (hW : ∀ t ∈ Icc a b, ‖W t-U‖ ≤ ‖U‖/2) :
    ∀ t ∈ Icc a b, ∀ v ∈ Icc a b, |t-v| ≤ 2*(‖X t‖+‖X v‖)/‖U‖ := by
  have hordered (t v : ℝ) (ht : t ∈ Icc a b) (hv : v ∈ Icc a b) (hvt : v ≤ t) :
      t-v ≤ 2*(‖X t‖+‖X v‖)/‖U‖ := by
    let G (t : ℝ) := X t-t • U
    have hder (t : ℝ) (ht : t ∈ Icc a b) : HasDerivWithinAt G (W t-U) (Icc a b) t := by
      have hU : HasDerivAt (fun t : ℝ => t • U) U t := by simpa using (hasDerivAt_id t).smul_const U
      exact (hZ t ht).sub hU.hasDerivWithinAt
    have hsec := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hder hW hv ht
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hvt)] at hsec
    have hEq : G t-G v = X t-X v-(t-v) • U := by dsimp [G]; rw [sub_smul]; abel
    rw [hEq] at hsec
    have htriangle : ‖(t-v) • U‖ ≤ ‖X t-X v‖+‖X t-X v-(t-v) • U‖ := by
      calc
        _ = ‖(X t-X v)-(X t-X v-(t-v) • U)‖ := by congr 1; abel
        _ ≤ _ := norm_sub_le _ _
    rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hvt)] at htriangle
    have hnorm := norm_sub_le (X t) (X v)
    exact (le_div_iff₀ hu).2 (by nlinarith)
  intro t ht v hv
  rcases le_total v t with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact hordered t v ht hv h
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h),add_comm (‖X t‖)]
    exact hordered v t hv ht h

/-- RP7's unclamped radius time-gap on actual core-visiting priced edges. -/
theorem reference_core_time_gap (δ T pad Cdata cdata Cgeom : ℝ) (Kgeom : ℕ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ s : PhysicalStep N, s.Valid T pad Cdata cdata → s.δ=δ →
    ∀ S : Finset (Fin N), ∀ back : Bool, EdgePrices s S back Cgeom Kgeom →
    ∀ e ∈ internalEdges s S, edgeRadius s back e ≤ 2*coreRadius δ N →
    ∀ t ∈ Icc s.a s.b, ∀ v ∈ Icc s.a s.b,
       |t-v| ≤ 2*(pairDist (refStep s back t) e.1 e.2+pairDist (refStep s back v) e.1 e.2)/edgeSpeed s back e := by
  obtain ⟨N₁,hfast⟩ := core_visit_fast δ T pad Cdata cdata Cgeom Kgeom hδ hδ'
  have he := (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₂,hN₂⟩ := eventually_atTop.mp (he.eventually_ge_atTop (4*Cdata))
  refine ⟨max (max N₁ N₂) 2,?_⟩
  intro N hN s hs hδs S back hP e he hr
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hp : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hD : 0 < spacingD N := by unfold spacingD; positivity
  have hcore : 0 < coreRadius δ N := by unfold coreRadius; positivity
  have hu := hfast N ((le_max_left _ _).trans ((le_max_left _ _).trans hN)) s hs hδs S back hP e he hr
  let X (t : ℝ) := (refStep s back t e.1).1-(refStep s back t e.2).1
  let W (t : ℝ) := (refStep s back t e.1).2-(refStep s back t e.2).2
  let U := (physical s (stepLaunch s back) e.1).2-(physical s (stepLaunch s back) e.2).2
  have heq : edgeSpeed s back e=‖U‖ := by
    unfold edgeSpeed pairSpeed at *
    have hle : edgeRadius s back e/spacingD N ≤ 8*coreRadius δ N/spacingD N :=
      div_le_div_of_nonneg_right (hr.trans (by linarith)) hD.le
    rcases le_total ‖U‖ (edgeRadius s back e/spacingD N) with h|h
    · rw [show ‖(physical s (stepLaunch s back) e.1).2 - (physical s (stepLaunch s back) e.2).2‖ = ‖U‖ from rfl,
        max_eq_right h] at hu
      linarith
    · exact max_eq_left h
  have hu' : 0 < ‖U‖ := by rw [← heq]; exact (div_pos (by positivity) hD).trans hu
  have hscale : coreRadius δ N/spacingD N = ((N:ℝ)^δ)*spacingD N := by
    unfold coreRadius spacingD
    rw [← Real.rpow_sub hp,← Real.rpow_add hp]
    congr 1; ring
  have hsmall : 2*Cdata*spacingD N ≤ ‖U‖/2 := by
    have h := mul_le_mul_of_nonneg_right (hN₂ N ((le_max_right _ _).trans ((le_max_left _ _).trans hN))) hD.le
    change 4*Cdata*spacingD N ≤ (N:ℝ)^δ*spacingD N at h
    rw [← hscale] at h
    rw [heq] at hu
    rw [mul_div_assoc] at hu
    have hh : 0 < coreRadius δ N/spacingD N := div_pos hcore hD
    linarith
  have hd (t : ℝ) (ht : t ∈ Icc s.a s.b) : HasDerivWithinAt X (W t) (Icc s.a s.b) t := by
    have hf (i : Fin N) : HasDerivAt (fun v => (refStep s back v i).1) (refStep s back t i).2 t :=
      (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t (refStep_deriv T pad Cdata cdata s hs back t ht i)
    exact ((hf e.1).sub (hf e.2)).hasDerivWithinAt
  rw [heq]
  exact unclamped_gap s.a s.b X W U hu' hd fun t ht =>
    (refStep_pair_vel_change T pad Cdata cdata s hs back e t ht).trans hsmall

end RepulsiveChaos.StepRest
