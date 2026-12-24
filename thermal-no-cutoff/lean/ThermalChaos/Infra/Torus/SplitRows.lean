module
public import ThermalChaos.Infra.Torus.SplitShort

@[expose] public section
namespace ThermalChaos.GreenProofs
open ThermalChaos ThermalChaos.Torus MeasureTheory Set
open scoped ENNReal Topology

noncomputable def geNear (g : Geometry) (s R : ℝ) (x : Pos) : ℝ :=
  if distance g x 0 < R then gcPositionPower g s x else 0

theorem geNear_nonneg (g : Geometry) (s R : ℝ) (x : Pos) : 0 ≤ geNear g s R x := by
  unfold geNear
  split_ifs
  · exact Real.rpow_nonneg ((gf_props g x 0).1) _
  · rfl

theorem geNear_periodic (s R : ℝ) : Periodic (geNear .torus s R) := by
  intro x k hk
  simp [geNear, distance, gcPositionPower, gc_nearRep_periodic x k hk]

theorem geNear_measurable (g : Geometry) (s R : ℝ) (hs : s=1 ∨ s=2) :
    Measurable (geNear g s R) := by
  unfold geNear
  have hd : Measurable (fun z : Pos => distance g z 0) := by
    cases g
    · change Measurable (fun z : Pos => ‖nearRepresentative (z-0)‖)
      simpa only [sub_zero] using gc_nearRep_measurable.norm
    · change Measurable (fun z : Pos => ‖z-0‖)
      simpa only [sub_zero] using (continuous_norm.measurable : Measurable (fun z : Pos => ‖z‖))
  exact Measurable.ite (measurableSet_lt hd measurable_const)
    (gc_positionPower_meas g s) measurable_const

noncomputable def geRadialNear (s R : ℝ) : Pos → ℝ :=
  (Metric.ball (0:Pos) R).indicator (fun z => ‖z‖^(-s))

theorem geRadialNear_integrable (s R : ℝ) (hs : s < 3) (hR : 0 < R) :
    Integrable (geRadialNear s R) :=
  (integrable_indicator_iff measurableSet_ball).mpr (CoulombCutoff.integrableOn_rpow_norm_ball hs hR)

theorem geNear_cell (s R : ℝ) (hs : s < 3) (hR : 0 < R) (hR' : R < 1/2) :
    IntegrableOn (geNear .torus s R) cell ∧
    (∫ x in cell, geNear .torus s R x) = ∫ x, geRadialNear s R x := by
  have hp (k : latticeSub) (x : Pos) : geNear .torus s R (k +ᵥ x) = geNear .torus s R x := by
    change geNear .torus s R ((k:Pos)+x) = _
    rw [add_comm]
    exact geNear_periodic s R x k k.2
  have he : EqOn (geNear .torus s R) (geRadialNear s R) centeredCell := by
    intro x hx
    simp [geNear,geRadialNear,distance,gcPositionPower,gc_nearRep_centered x hx,indicator,Metric.mem_ball,dist_zero_right]
  have hball : Metric.ball (0:Pos) R ⊆ centeredCell := by
    intro y hy i
    have hn : ‖y‖ < R := by simpa [Metric.mem_ball,dist_zero_right] using hy
    have hi : |y i| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i
    have h := abs_lt.mp (hi.trans_lt hn)
    constructor <;> linarith
  refine ⟨?_,?_⟩
  · rw [unitCell_fundamental.integrableOn_iff centeredCell_fundamental hp,
      integrableOn_congr_fun he centeredCell_measurable]
    exact (geRadialNear_integrable s R hs hR).integrableOn
  · rw [unitCell_fundamental.setIntegral_eq centeredCell_fundamental hp,
      setIntegral_congr_fun centeredCell_measurable he]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    exact indicator_of_notMem (fun h => hx (hball h)) _

theorem geNear_row (g : Geometry) (s R : ℝ) (hs : s < 3) (hR : 0 < R) (hR' : R < 1/2)
    (x : Pos) :
    Integrable (fun y : Position g => geNear g s R (x-y.val)) (positionMeasure g) ∧
    (∫ y : Position g, geNear g s R (x-y.val) ∂positionMeasure g) = ∫ z, geRadialNear s R z := by
  cases g with
  | torus =>
    let F := geNear .torus s R
    let G := fun y => F (x+y)
    have hF := geNear_periodic s R
    have hG : Periodic G := by
      intro y k hk
      change F (x+(y+k)) = F (x+y)
      rw [← add_assoc]
      exact hF _ _ hk
    obtain ⟨hIc,hJ⟩ := geNear_cell s R hs hR hR'
    have hi := gb_cell_reflect_integrable hG (gc_cell_add_integrable hF hIc x)
    have hmap : Integrable (fun y : Pos => F (x-y)) (volume.restrict cell) := by
      change Integrable (fun y => G (-y)) (volume.restrict cell) at hi
      simpa only [G,sub_eq_add_neg] using hi
    rw [← map_comap_subtypeVal unitCell_measurable,(MeasurableEmbedding.subtypeVal unitCell_measurable).integrable_map_iff] at hmap
    exact ⟨hmap,(gc_cell_translate hF hIc x).trans hJ⟩
  | trap ω =>
    have he : geNear (.trap ω) s R = geRadialNear s R := by
      funext z
      simp [geNear,geRadialNear,indicator,distance,Metric.mem_ball,dist_zero_right,gcPositionPower]
    rw [he]
    have hmp : MeasurePreserving (fun y : Pos => x-y) volume volume :=
      (measurePreserving_add_left (volume : Measure Pos) x).comp (Measure.measurePreserving_neg volume)
    have hE : MeasurableEmbedding (fun y : Pos => x-y) :=
      (Homeomorph.addLeft x).measurableEmbedding.comp (Homeomorph.neg Pos).measurableEmbedding
    have hI := hmp.integrable_comp_of_integrable (geRadialNear_integrable s R hs hR)
    have hJ := hmp.integral_comp hE (geRadialNear s R)
    have hmap := (map_comap_subtypeVal (MeasurableSet.univ : MeasurableSet (univ : Set Pos))) (μ := volume)
    rw [Measure.restrict_univ] at hmap
    change Integrable (fun y : ↥(univ : Set Pos) => geRadialNear s R (x-y.val)) (volume.comap Subtype.val) ∧
        (∫ y : ↥(univ : Set Pos), geRadialNear s R (x-y.val) ∂volume.comap Subtype.val) = _
    have hm := MeasurableEmbedding.subtypeVal (MeasurableSet.univ : MeasurableSet (univ : Set Pos))
    refine ⟨?_,?_⟩
    · rw [← hmap,hm.integrable_map_iff] at hI
      exact hI
    · have he := hm.integral_map (μ := (volume : Measure Pos).comap (Subtype.val : ↥(univ : Set Pos) → Pos)) (fun y => geRadialNear s R (x-y))
      rw [hmap] at he
      exact he.symm.trans hJ

theorem ge_weighted_short_row (g : Geometry) (M : ℝ) (hM : 0 < M) {ρ : Position g → ℝ}
    (hρ : probabilityDensity g M ρ) {F P : Position g → ℝ} (hF : Measurable F) (hF0 : ∀ y, 0 ≤ F y)
    (hP : Integrable P (positionMeasure g)) (hP0 : ∀ y, 0 ≤ P y) (hFP : ∀ y, F y ≤ P y) :
    Integrable F (mu g ρ) ∧ (∫ y,F y ∂mu g ρ) ≤ M*(∫ y,P y ∂positionMeasure g) := by
  have hm := hρ.1.ennreal_ofReal
  have hlt : ∀ᵐ y ∂positionMeasure g, ENNReal.ofReal (ρ y) < ∞ := Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hdom : Integrable (fun y => M*P y) (positionMeasure g) := hP.const_mul M
  have hle : (fun y => ρ y*F y) ≤ᵐ[positionMeasure g] fun y => M*P y := by
    filter_upwards [hρ.2.1] with y hy
    exact (mul_le_mul_of_nonneg_left (hFP y) hy.1).trans (mul_le_mul_of_nonneg_right hy.2 (hP0 y))
  have hI : Integrable (fun y => ρ y*F y) (positionMeasure g) := by
    apply hdom.mono' (hρ.1.mul hF).aestronglyMeasurable
    filter_upwards [hρ.2.1,hle] with y hy h
    change ‖ρ y*F y‖ ≤ M*P y
    rw [Real.norm_of_nonneg (mul_nonneg hy.1 (hF0 y))]
    exact h
  have hEq : (fun y => (ENNReal.ofReal (ρ y)).toReal • F y) =ᵐ[positionMeasure g] fun y => ρ y*F y := by
    filter_upwards [hρ.2.1] with y hy
    rw [ENNReal.toReal_ofReal hy.1,smul_eq_mul]
  refine ⟨(integrable_withDensity_iff_integrable_smul₀' hm.aemeasurable hlt).2 (hI.congr hEq.symm),?_⟩
  rw [mu,integral_withDensity_eq_integral_toReal_smul₀ hm.aemeasurable hlt,integral_congr_ae hEq]
  exact (integral_mono_ae hI hdom hle).trans_eq (integral_const_mul _ _)

theorem ge_one_row (g : Geometry) (hg : ValidGeometry g) (M : ℝ) (hM : 0 < M)
    (a : ℝ) (ha : 0 < a) (ha' : a < 1/16) (ρ : Position g → ℝ) (hρ : probabilityDensity g M ρ)
    (x : Position g) (n : ℕ) (hn : n=1 ∨ n=2) :
    Integrable (fun y : Position g => shortGreen g a (x.val-y.val)^n) (mu g ρ) ∧
      (∫ y, shortGreen g a (x.val-y.val)^n ∂mu g ρ) ≤ M*(4*Real.pi*(2*a)^(3-(n:ℝ))/(3-(n:ℝ))) := by
  have hn3 : (n:ℝ) < 3 := by rcases hn with rfl|rfl <;> norm_num
  obtain ⟨hm,hev,hev',hp⟩ := ge_short_props g hg a ha ha'
  let F := fun y : Position g => shortGreen g a (x.val-y.val)^n
  let P := fun y : Position g => geNear g n (2*a) (x.val-y.val)
  obtain ⟨hI,hJ⟩ := geNear_row g n (2*a) hn3 (by positivity) (by linarith) x.val
  have hF : Measurable F := (hm.comp (measurable_const.sub measurable_subtype_coe)).pow_const n
  have hF0 (y : Position g) : 0 ≤ F y := pow_nonneg (hp _).1 _
  have hFP (y : Position g) : F y ≤ P y := by
    let z := x.val-y.val
    change shortGreen g a z ^ n ≤ geNear g n (2*a) z
    unfold geNear
    by_cases h : distance g z 0 < 2*a
    · rw [if_pos h]
      have hD : 0 ≤ distance g z 0 := (gf_props g z 0).1
      have hh := pow_le_pow_left₀ (hp z).1 (hp z).2.1 n
      rcases hn with rfl|rfl
      · simpa [gcPositionPower,Real.rpow_neg_one] using hh
      · simpa [gcPositionPower,gc_rpow_inv_two _ hD] using hh
    · rw [if_neg h,(hp z).2.2 (le_of_not_gt h)]
      rcases hn with rfl|rfl <;> norm_num
  obtain ⟨hi,hb⟩ := ge_weighted_short_row g M hM hρ hF hF0 hI (fun y => geNear_nonneg _ _ _ _) hFP
  refine ⟨hi,?_⟩
  change _ ≤ _ at hb
  rw [hJ,geRadialNear,integral_indicator measurableSet_ball,CoulombCutoff.integral_rpow_norm_ball hn3 (by positivity)] at hb
  exact hb

theorem ge_short_rows (g : Geometry) (hg : ValidGeometry g) (M : ℝ) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → a < 1/16 → ∀ ρ : Position g → ℝ, probabilityDensity g M ρ →
      ∀ x : Position g,
        Integrable (fun y : Position g => shortGreen g a (x.val - y.val)) (mu g ρ) ∧
        Integrable (fun y : Position g => (shortGreen g a (x.val - y.val)) ^ 2) (mu g ρ) ∧
        (∫ y, shortGreen g a (x.val - y.val) ∂mu g ρ) ≤ C * a ^ 2 ∧
        (∫ y, (shortGreen g a (x.val - y.val)) ^ 2 ∂mu g ρ) ≤ C * a := by
  refine ⟨8*Real.pi*M,by positivity,fun a ha ha' ρ hρ x => ?_⟩
  obtain ⟨hI,hB⟩ := ge_one_row g hg M hM a ha ha' ρ hρ x 1 (Or.inl rfl)
  obtain ⟨hI',hB'⟩ := ge_one_row g hg M hM a ha ha' ρ hρ x 2 (Or.inr rfl)
  simp only [pow_one] at hI hB
  norm_num at hB hB'
  exact ⟨hI,hI',hB.trans (by ring_nf; exact le_rfl),hB'.trans (by ring_nf; exact le_rfl)⟩

end ThermalChaos.GreenProofs
