module
public import ThermalChaos.Infra.Torus.SplitRows
public import ThermalChaos.Infra.Torus.SplitLaplacian

@[expose] public section
namespace ThermalChaos.GreenProofs
open ThermalChaos ThermalChaos.Torus MeasureTheory Set
open scoped ENNReal Topology

theorem ge_nu_bound : ∃ D : ℝ, 0 < D ∧ ∀ a : ℝ, 0 < a → ∀ y, nu a y ≤ D/a^3 := by
  let m := ∫ y, bump y
  have hm : 0 < m := gd_bump_mass_pos
  refine ⟨m⁻¹,inv_pos.mpr hm,fun a ha y => ?_⟩
  obtain ⟨hc,hn,hr,hz,hcomp,hmass⟩ := gd_eta_facts a ha
  have hi := gd_eta_integrable a ha
  have hden : 0 < a^3*m := mul_pos (pow_pos ha _) hm
  have hη (z : Pos) : eta a z ≤ m⁻¹/a^3 := by
    unfold eta
    change bump (a⁻¹ • z)/(a^3*m) ≤ m⁻¹/a^3
    have hb (w : Pos) : bump w ≤ 1 := by
      unfold bump
      split_ifs with h
      · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (inv_nonneg.mpr (by nlinarith [norm_nonneg w])))
      · norm_num
    calc
      _ ≤ 1/(a^3*m) := div_le_div_of_nonneg_right (hb _) hden.le
      _ = _ := by field_simp
  unfold nu
  have hI : Integrable (fun t => eta a (y-t)*eta a t) :=
    ((hc.continuous.comp (continuous_const.sub continuous_id)).mul hc.continuous).integrable_of_hasCompactSupport
      hcomp.mul_left
  calc
    _ ≤ ∫ t, (m⁻¹/a^3)*eta a t := integral_mono hI (hi.const_mul _) (fun t => mul_le_mul_of_nonneg_right (hη _) (hn t))
    _ = _ := by rw [integral_const_mul,hmass,mul_one]

def geDomain (g : Geometry) : Set Pos := match g with
  | .torus => centeredCell
  | .trap _ => univ

theorem geDomain_measurable (g : Geometry) : MeasurableSet (geDomain g) := by
  cases g
  · exact centeredCell_measurable
  · exact MeasurableSet.univ

theorem ge_nu_zero_compl (g : Geometry) (a : ℝ) (ha : 0 < a) (ha' : a < 1/16)
    (y : Pos) (hy : y ∉ geDomain g) : nu a y = 0 := by
  apply (gd_nu_facts a ha).2.2.2.1
  by_contra! h
  apply hy
  cases g
  · intro i
    have hi : |y i| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i
    have hh := abs_lt.mp (hi.trans_lt h)
    constructor <;> linarith
  · trivial

theorem geNear_domain (g : Geometry) (s R : ℝ) (hs : s < 3) (hR : 0 < R) (hR' : R < 1/2)
    (x : Pos) :
    IntegrableOn (fun y : Pos => geNear g s R (x-y)) (geDomain g) ∧
      (∫ y in geDomain g, geNear g s R (x-y)) = ∫ z, geRadialNear s R z := by
  cases g with
  | torus =>
    let F := geNear .torus s R
    let G := fun y => F (x+y)
    have hp := geNear_periodic s R
    have hG : Periodic G := by
      intro y k hk
      change F (x+(y+k)) = F (x+y)
      rw [← add_assoc]
      exact hp _ _ hk
    let H := fun y => F (x-y)
    have hH : Periodic H := by
      intro y k hk
      change F (x-(y+k)) = F (x-y)
      rw [show x-(y+k)=x-y+(-k) by abel]
      exact hp _ _ (latticeSub.neg_mem hk)
    obtain ⟨hIc,hJ⟩ := geNear_cell s R hs hR hR'
    have hi := gb_cell_reflect_integrable hG (gc_cell_add_integrable hp hIc x)
    have hI : IntegrableOn H cell := by
      change IntegrableOn (fun y => G (-y)) cell at hi
      simpa only [H,G,sub_eq_add_neg] using hi
    have hp' (k : latticeSub) (y : Pos) : H (k +ᵥ y) = H y := by
      change H ((k:Pos)+y) = _
      rw [add_comm]
      exact hH y k k.2
    change IntegrableOn H centeredCell ∧ (∫ y in centeredCell,H y) = _
    refine ⟨(unitCell_fundamental.integrableOn_iff centeredCell_fundamental hp').mp hI,?_⟩
    rw [← unitCell_fundamental.setIntegral_eq centeredCell_fundamental hp']
    have he := gb_cell_reflect hG
    change (∫ y in cell, G (-y)) = ∫ y in cell,G y at he
    rw [show H = fun y => G (-y) by funext y; simp [H,G,sub_eq_add_neg],he,gc_cell_add hp x]
    exact hJ
  | trap ω =>
    have he : geNear (.trap ω) s R = geRadialNear s R := by
      funext z
      simp [geNear,geRadialNear,indicator,distance,Metric.mem_ball,dist_zero_right,gcPositionPower]
    rw [he]
    change IntegrableOn (fun y : Pos => geRadialNear s R (x-y)) univ ∧ (∫ y : Pos in univ, geRadialNear s R (x-y)) = _
    rw [integrableOn_univ,setIntegral_univ]
    have hmp : MeasurePreserving (fun y : Pos => x-y) volume volume :=
      (measurePreserving_add_left (volume : Measure Pos) x).comp (Measure.measurePreserving_neg volume)
    have hE : MeasurableEmbedding (fun y : Pos => x-y) :=
      (Homeomorph.addLeft x).measurableEmbedding.comp (Homeomorph.neg Pos).measurableEmbedding
    exact ⟨hmp.integrable_comp_of_integrable (geRadialNear_integrable s R hs hR),
      hmp.integral_comp hE (geRadialNear s R)⟩

theorem ge_smooth_bound (g : Geometry) (hg : ValidGeometry g) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → a < 1/16 → ∀ x, |smoothGreen g a x| ≤ C / a := by
  obtain ⟨C,hC,hm,hs,hev,hb,hrows⟩ := green_bounds_proof g hg
  obtain ⟨D,hD,hν⟩ := ge_nu_bound
  refine ⟨C*(1+8*Real.pi*D),by positivity,fun a ha ha' x => ?_⟩
  obtain ⟨hc,hn,hr,hz,hcomp,hmass⟩ := gd_nu_facts a ha
  have hi : Integrable (nu a) := hc.continuous.integrable_of_hasCompactSupport hcomp
  let W := geDomain g
  let P := fun y => geNear g 1 (2*a) (x-y)
  obtain ⟨hP,hJ⟩ := geNear_domain g 1 (2*a) (by norm_num) (by positivity) (by linarith) x
  have hP0 (y : Pos) : 0 ≤ P y := geNear_nonneg _ _ _ _
  have hnz (y : Pos) (hy : y ∉ W) : nu a y = 0 := ge_nu_zero_compl g a ha ha' y hy
  have hM : (∫ y in W, nu a y) = 1 := (setIntegral_eq_integral_of_forall_compl_eq_zero hnz).trans hmass
  have hI : Integrable (fun y => nu a y*green g (x-y)) :=
    hcomp.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ) hc.continuous (ge_green_locallyIntegrable g) x
  have hAbs : Integrable (fun y => |green g (x-y)| *nu a y) := by
    convert hI.norm using 1
    funext y
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (hn y),mul_comm]
    rfl
  have hPoint (y : Pos) : |green g (x-y)| *nu a y ≤
      C*((1+(2*a)⁻¹)*nu a y+(D/a^3)*P y) := by
    have hB : |green g (x-y)| ≤ C*(1+(distance g (x-y) 0)⁻¹) := by
      by_cases h : x-y ∈ singularSet g
      · rw [gc_green_diagonal g h,abs_zero]
        have hp : 0 ≤ (distance g (x-y) 0)⁻¹ := inv_nonneg.mpr (gf_props g _ _).1
        positivity
      · exact (hb _ h).2.1
    have hr : 0 ≤ (distance g (x-y) 0)⁻¹ := inv_nonneg.mpr (gf_props g _ _).1
    calc
      _ ≤ C*(1+(distance g (x-y) 0)⁻¹)*nu a y := mul_le_mul_of_nonneg_right hB (hn y)
      _ ≤ _ := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hC.le
        by_cases h : distance g (x-y) 0 < 2*a
        · have he : P y = (distance g (x-y) 0)⁻¹ := by simp [P,geNear,gcPositionPower,h,Real.rpow_neg_one]
          rw [he]
          nlinarith [mul_le_mul_of_nonneg_right (hν a ha y) hr,
            mul_nonneg (inv_nonneg.mpr (show 0 ≤ 2*a by positivity)) (hn y)]
        · have he : P y = 0 := by simp [P,geNear,h]
          rw [he,mul_zero,add_zero]
          apply mul_le_mul_of_nonneg_right _ (hn y)
          have hh := inv_anti₀ (show 0 < 2*a by positivity) (le_of_not_gt h)
          linarith
  have hDom : IntegrableOn (fun y => C*((1+(2*a)⁻¹)*nu a y+(D/a^3)*P y)) W :=
    (((hi.integrableOn.const_mul _).add (hP.const_mul _)).const_mul _)
  have hJ' : (∫ y in W,P y) = 8*Real.pi*a^2 := by
    change (∫ y in W,P y) = _
    rw [hJ,geRadialNear,integral_indicator measurableSet_ball,CoulombCutoff.integral_rpow_norm_ball (s:=1) (by norm_num) (by positivity)]
    norm_num
    ring
  calc
    |smoothGreen g a x| ≤ ∫ y, |green g (x-y)| *nu a y := by
      unfold smoothGreen
      rw [← Real.norm_eq_abs]
      convert norm_integral_le_integral_norm (fun y => green g (x-y)*nu a y) using 1
      congr 1
      funext y
      rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (hn y)]
    _ = ∫ y in W, |green g (x-y)| *nu a y := (setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by rw [hnz y hy,mul_zero])).symm
    _ ≤ ∫ y in W, C*((1+(2*a)⁻¹)*nu a y+(D/a^3)*P y) := integral_mono hAbs.integrableOn hDom hPoint
    _ = C*((1+(2*a)⁻¹)+(D/a^3)*(8*Real.pi*a^2)) := by
      rw [integral_const_mul,integral_add (hi.integrableOn.const_mul _) (hP.const_mul _),integral_const_mul,integral_const_mul,hM,hJ',mul_one]
    _ ≤ _ := by
      rw [le_div_iff₀ ha]
      field_simp
      nlinarith

end ThermalChaos.GreenProofs
