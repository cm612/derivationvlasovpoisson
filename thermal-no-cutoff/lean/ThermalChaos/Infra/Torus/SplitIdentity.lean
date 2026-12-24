module
public import ThermalChaos.Infra.Torus.SplitPoisson
public import ThermalChaos.Infra.Torus.SplitBound
public import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section
namespace ThermalChaos.GreenProofs
open ThermalChaos ThermalChaos.Torus MeasureTheory Set Filter InnerProductSpace
open scoped Topology ENNReal

theorem ge_inv_harmonic {x : Pos} (hx : x ≠ 0) :
    Laplacian.laplacian invRadius x = 0 := by
  let f := fun y : Pos => ‖y‖^2
  let g := fun r : ℝ => r^(-(1/2:ℝ))
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hf : ContDiffAt ℝ 2 f x := (contDiff_norm_sq ℝ).contDiffAt
  have hfp : 0 < f x := by dsimp [f]; positivity
  have hg : ContDiffAt ℝ 2 g (f x) := contDiffAt_id.rpow_const_of_ne hfp.ne'
  have he : invRadius = fun y => g (f y) := by
    funext y
    unfold invRadius g f
    rw [← Real.rpow_natCast_mul (norm_nonneg y)]
    norm_num [Real.rpow_neg_one]
  have hgrad : gradient f x = (2 : ℝ) • x := by
    apply HasGradientAt.gradient
    apply hasGradientAt_iff_hasFDerivAt.mpr
    rw [map_smul]
    change HasFDerivAt (fun y : Pos => ‖y‖^2) ((2 : ℝ) • innerSL ℝ x) x
    simpa only [two_smul] using (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  rw [he,occ_laplacian_comp hf hg,occ_laplacian_norm_sq,hgrad]
  simp only [g,Real.deriv_rpow_const',deriv_const_mul_field,Real.deriv_rpow_const,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
  change (-(1/2:ℝ))*(‖x‖^2)^(-(1/2:ℝ)-1)*6 +
    (-(1/2:ℝ))*((-(1/2:ℝ)-1)*(‖x‖^2)^(-(1/2:ℝ)-1-1))*(2*‖x‖)^2 = _
  rw [← Real.rpow_natCast_mul hr.le,← Real.rpow_natCast_mul hr.le]
  norm_num
  field_simp
  <;> ring


theorem ge_euclidH_smoothAt (a : ℝ) (ha : 0 < a) {x : Pos} (hx : x ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (euclidH a) x := by
  have hS := ge_smooth (.trap 1) (by norm_num [ValidGeometry]) a ha
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) invRadius x :=
    (contDiffAt_id.norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)
  apply (h1.sub hS.contDiffAt).congr_of_eventuallyEq
  filter_upwards [isOpen_compl_singleton.mem_nhds (show x ∉ ({0}:Set Pos) from hx)] with y hy
  simp [euclidH,show y ≠ 0 from hy]

theorem ge_euclidH_lap (a : ℝ) (ha : 0 < a) {x : Pos} (hx : x ≠ 0) :
    Laplacian.laplacian (euclidH a) x = 4*Real.pi*nu a x := by
  have hS : ContDiff ℝ 2 (smoothGreen (.trap 1) a) := (ge_smooth (.trap 1) (by norm_num [ValidGeometry]) a ha).of_le (by norm_num)
  have h1 : ContDiffAt ℝ 2 invRadius x := (contDiffAt_id.norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)
  have he : euclidH a =ᶠ[𝓝 x] fun y => invRadius y-smoothGreen (.trap 1) a y := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (show x ∉ ({0}:Set Pos) from hx)] with y hy
    simp [euclidH,show y ≠ 0 from hy]
  rw [(InnerProductSpace.laplacian_congr_nhds he).eq_of_nhds]
  change Laplacian.laplacian (invRadius - smoothGreen (.trap 1) a) x = _
  rw [h1.laplacian_sub hS.contDiffAt,
    ge_inv_harmonic hx,← gb_laplacian_bridge hS.contDiffAt,ge_trap_smooth_lap a ha x]
  ring

theorem ge_short_smoothAt (a : ℝ) (ha : 0 < a) (ha' : a < 1/16) {x : Pos} (hx : x ∉ lattice) :
    ContDiffAt ℝ (⊤ : ℕ∞) (shortGreen .torus a) x := by
  rw [show shortGreen .torus a = periodize (euclidH a) from funext (ge_short_periodize a)]
  apply periodize_contDiffAt _ (fun y hy => (gd_euclidH_facts a ha y).2.2 (by linarith)) x
  intro m
  exact ge_euclidH_smoothAt a ha (fun h => hx (sub_eq_zero.mp h ▸ m.2))

theorem ge_short_lap (a : ℝ) (ha : 0 < a) (ha' : a < 1/16) {x : Pos} (hx : x ∉ lattice) :
    laplacian (shortGreen .torus a) x = 4*Real.pi*periodize (nu a) x := by
  have hs : ContDiffAt ℝ 2 (shortGreen .torus a) x := (ge_short_smoothAt a ha ha' hx).of_le (by norm_num)
  rw [gb_laplacian_bridge hs,show shortGreen .torus a = periodize (euclidH a) from funext (ge_short_periodize a)]
  have hS (y : Pos) (hy : 1/4 < ‖y‖) : euclidH a y=0 := (gd_euclidH_facts a ha y).2.2 (by linarith)
  have hN (y : Pos) (hy : 1/4 < ‖y‖) : 4*Real.pi*nu a y=0 := by
    rw [(gd_nu_facts a ha).2.2.2.1 _ (by linarith),mul_zero]
  rw [periodize_laplacian _ (fun y => 4*Real.pi*nu a y) hS hN x
    (fun m => ge_euclidH_lap a ha (fun h => hx (sub_eq_zero.mp h ▸ m.2)))]
  unfold periodize
  rw [tsum_mul_left]

theorem ge_smooth_periodic (a : ℝ) : Periodic (smoothGreen .torus a) := by
  intro x k hk
  unfold smoothGreen
  congr 1
  funext y
  change torusGreen (x+k-y)*nu a y = torusGreen (x-y)*nu a y
  rw [show x+k-y=x-y+k by abel,gb_torusGreen_spec.periodic _ _ hk]

theorem ge_torus_split (a : ℝ) (ha : 0 < a) (ha' : a < 1/16) :
    ∃ c : ℝ, ∀ x ∉ lattice,
      torusGreen x = smoothGreen .torus a x + shortGreen .torus a x + c := by
  classical
  obtain ⟨r,hr,hr',h,hc,hnear⟩ := gb_torusGreen_spec.singular
  let S := smoothGreen .torus a
  let E := smoothGreen (.trap 1) a
  let Q := shortGreen .torus a
  let D : Pos → ℝ := fun x => if x ∈ lattice then h 0-S x+E 0 else torusGreen x-S x-Q x
  have hSp : Periodic S := ge_smooth_periodic a
  have hQp : Periodic Q := by
    intro x k hk
    dsimp [Q]
    rw [ge_short_periodize,ge_short_periodize,periodize_periodic _ _ _ hk]
  have hSc : ContDiff ℝ (⊤ : ℕ∞) S := ge_smooth .torus (by trivial) a ha
  have hEc : ContDiff ℝ (⊤ : ℕ∞) E := ge_smooth (.trap 1) (by norm_num [ValidGeometry]) a ha
  have hDp : Periodic D := by
    intro x k hk
    simp only [D,gb_lattice_add_iff x k hk,hSp x k hk,hQp x k hk,gb_torusGreen_spec.periodic x k hk]
  have hDnear (k : Pos) (hk : k ∈ lattice) :
      D =ᶠ[𝓝 k] fun z => h (z-k)-S z+E (z-k) := by
    filter_upwards [(isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const).mem_nhds
      (show ‖k-k‖ < min r (1/3) by simpa using lt_min hr (by norm_num : (0:ℝ) < 1/3))] with z hz
    change ‖z-k‖ < min r (1/3) at hz
    by_cases he : z=k
    · subst z
      simp [D,hk]
    · have hz0 := norm_pos_iff.mpr (sub_ne_zero.mpr he)
      have hn : z ∉ lattice := by
        intro hh
        have hbig := lattice_norm_ge (z-k) (latticeSub.sub_mem hh hk) (sub_ne_zero.mpr he)
        linarith [hz.trans_le (min_le_right _ _)]
      have hG := gb_torusGreen_spec.periodic (z-k) k hk
      have hQ := hQp (z-k) k hk
      rw [sub_add_cancel] at hG hQ
      have hQnear : Q (z-k) = euclidH a (z-k) := by
        dsimp [Q]
        rw [ge_short_periodize,periodize_near_zero _ (fun y hy => (gd_euclidH_facts a ha y).2.2 (by linarith))
          (hz.trans_le (min_le_right _ _))]
      change (if z ∈ lattice then h 0-S z+E 0 else torusGreen z-S z-Q z) = _
      rw [if_neg hn,hG,hnear _ hz0 (hz.trans_le (min_le_left _ _)),hQ,hQnear]
      rw [euclidH,if_neg (sub_ne_zero.mpr he)]
      change invRadius (z-k)+h (z-k)-S z-(invRadius (z-k)-E (z-k)) = _
      ring
  have hD : ContDiff ℝ (⊤ : ℕ∞) D := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ lattice
    · exact (((hc.comp (contDiff_id.sub contDiff_const)).sub hSc).add
        (hEc.comp (contDiff_id.sub contDiff_const))).contDiffAt.congr_of_eventuallyEq (hDnear x hx)
    · have hC := ((gb_torusGreen_spec.smooth.contDiffAt (gb_lattice_closed.isOpen_compl.mem_nhds hx)).sub hSc.contDiffAt).sub
        (ge_short_smoothAt a ha ha' hx)
      apply hC.congr_of_eventuallyEq
      filter_upwards [gb_lattice_closed.isOpen_compl.mem_nhds hx] with y hy
      simp [D,Q,show y ∉ lattice from hy]
  have hL (x : Pos) (hx : x ∉ lattice) : laplacian D x=0 := by
    have he : D =ᶠ[𝓝 x] fun z => torusGreen z-S z-Q z := by
      filter_upwards [gb_lattice_closed.isOpen_compl.mem_nhds hx] with y hy
      simp [D,show y ∉ lattice from hy]
    have hGx : ContDiffAt ℝ 2 torusGreen x := (gb_torusGreen_spec.smooth.contDiffAt (gb_lattice_closed.isOpen_compl.mem_nhds hx)).of_le (by norm_num)
    have hSx : ContDiffAt ℝ 2 S x := hSc.contDiffAt.of_le (by norm_num)
    have hQx : ContDiffAt ℝ 2 Q x := (ge_short_smoothAt a ha ha' hx).of_le (by norm_num)
    have hDx : ContDiffAt ℝ 2 D x := hD.contDiffAt.of_le (by norm_num)
    rw [gb_laplacian_bridge hDx,
      (InnerProductSpace.laplacian_congr_nhds he).eq_of_nhds]
    change Laplacian.laplacian (torusGreen-S-Q) x = 0
    have hGS : ContDiffAt ℝ 2 (torusGreen-S) x := hGx.sub hSx
    rw [hGS.laplacian_sub hQx,
      hGx.laplacian_sub hSx,← gb_laplacian_bridge hGx,← gb_laplacian_bridge hSx,← gb_laplacian_bridge hQx]
    change laplacian torusGreen x-laplacian (smoothGreen .torus a) x-laplacian (shortGreen .torus a) x=0
    rw [gb_torusGreen_poisson_off x hx,ge_torus_smooth_lap a ha ha' x,ge_short_lap a ha ha' hx]
    ring
  have hLc := (gb_lap_smooth hD).continuous
  have hLall : ∀ x, laplacian D x=0 := by
    have he : laplacian D =ᵐ[volume] fun _ => 0 := by
      filter_upwards [gb_ae_off_lattice] with x hx
      exact hL x hx
    exact congrFun (Measure.eq_of_ae_eq he hLc continuous_const)
  refine ⟨D 0,fun x hx => ?_⟩
  have hh := gb_periodic_harmonic_const (hD.of_le (by norm_num)) hDp hLall x 0
  simp only [D,hx,if_false] at hh
  change torusGreen x=S x+Q x+D 0
  linarith

theorem green_split_proof (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hC : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → a < 1/16 →
      ContDiff ℝ (⊤ : ℕ∞) (smoothGreen g a) ∧
      (∀ x, |smoothGreen g a x| ≤ C/a) ∧
      (∀ x, smoothGreen g a (-x) = smoothGreen g a x ∧
        shortGreen g a (-x) = shortGreen g a x) ∧
      Measurable (shortGreen g a) ∧
      (∀ x, 0 ≤ shortGreen g a x ∧
        shortGreen g a x ≤ (distance g x 0)⁻¹ ∧
        (2*a ≤ distance g x 0 → shortGreen g a x=0)) ∧
      (∃ c : ℝ, ∀ x ∉ singularSet g,
        green g x = smoothGreen g a x + shortGreen g a x + c) ∧
      ∀ ρ, probabilityDensity g Cρ ρ → ∀ x : Position g,
        Integrable (fun y => shortGreen g a (x.val-y.val)) (mu g ρ) ∧
        Integrable (fun y => (shortGreen g a (x.val-y.val))^2) (mu g ρ) ∧
        (∫ y, shortGreen g a (x.val-y.val) ∂mu g ρ) ≤ C*a^2 ∧
        (∫ y, (shortGreen g a (x.val-y.val))^2 ∂mu g ρ) ≤ C*a := by
  obtain ⟨C₁,hC₁,hB⟩ := ge_smooth_bound g hg
  obtain ⟨C₂,hC₂,hR⟩ := ge_short_rows g hg Cρ hC
  refine ⟨max C₁ C₂,hC₁.trans_le (le_max_left _ _),fun a ha ha' => ?_⟩
  obtain ⟨hM,hSp,hQp,hP⟩ := ge_short_props g hg a ha ha'
  refine ⟨ge_smooth g hg a ha,fun x => (hB a ha ha' x).trans (div_le_div_of_nonneg_right (le_max_left _ _) ha.le),
    fun x => ⟨hSp x,hQp x⟩,hM,hP,?_,?_⟩
  · cases g with
    | torus => exact ge_torus_split a ha ha'
    | trap ω =>
      refine ⟨0,fun x hx => ?_⟩
      have hx' : x ≠ 0 := hx
      change invRadius x = smoothGreen (.trap ω) a x+euclidH a x+0
      rw [euclidH,if_neg hx']
      have he : smoothGreen (.trap ω) a x = smoothGreen (.trap 1) a x := rfl
      rw [he]
      ring
  · intro ρ hρ x
    obtain ⟨hI,hI',hB',hB''⟩ := hR a ha ha' ρ hρ x
    exact ⟨hI,hI',hB'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)),
      hB''.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ha.le)⟩

end ThermalChaos.GreenProofs
