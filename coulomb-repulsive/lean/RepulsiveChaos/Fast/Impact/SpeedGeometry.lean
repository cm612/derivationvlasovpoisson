module
public import RepulsiveChaos.Fast.Impact.Oscillation

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set

theorem fast_scaledX_integral {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (i : Fin n)
    {x y : ℝ} (hx : x ∈ Icc 0 (H*s)) (hy : y ∈ Icc 0 (H*s)) (hxy : x ≤ y) :
    a.x (y/H) i - a.x (x/H) i = ∫ u in x..y, scaledV a H u i := by
  obtain ⟨_,_,hAC,hder,hcont⟩ := StressChord.path_regularity p a ha hH hs i
  have hsub : Icc x y ⊆ Icc 0 (H*s) := Icc_subset_Icc hx.1 hy.2
  have hH1 := hH.choose_spec.2.1
  have hxc : ContinuousOn (fun u => a.x (u/H) i) (Icc x y) :=
    (continuousOn_time (ha.continuous_x i) hH1 hs).mono hsub
  have hVi : IntervalIntegrable (fun u => scaledV a H u i) volume x y := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hxy]
    exact hcont.mono hsub
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy hxc
    (fun u hu => hder u ⟨lt_of_le_of_lt hx.1 hu.1,lt_of_lt_of_le hu.2 hy.2⟩) hVi).symm

theorem fast_relX_integral {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (i j : Fin n)
    {x y : ℝ} (hx : x ∈ Icc 0 (H*s)) (hy : y ∈ Icc 0 (H*s)) (hxy : x ≤ y) :
    relX a (y/H) i j - relX a (x/H) i j = ∫ u in x..y, scaledW a H u i j := by
  have hVi (k : Fin n) : IntervalIntegrable (fun u => scaledV a H u k) volume x y := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hxy]
    exact ((StressChord.path_regularity p a ha hH hs k).2.2.2.2).mono (Icc_subset_Icc hx.1 hy.2)
  unfold scaledW
  rw [intervalIntegral.integral_sub (hVi i) (hVi j),← fast_scaledX_integral p a ha hH hs i hx hy hxy,
    ← fast_scaledX_integral p a ha hH hs j hx hy hxy]
  unfold relX
  abel

theorem fast_relX_error {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {H s rho : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (i j : Fin n) (e : ℝ × ℝ)
    (he : retainedExcursion a H s rho i j e)
    (hosc : ∀ τ ∈ Icc e.1 e.2, ∀ τ' ∈ Icc e.1 e.2,
      ‖scaledW a H τ i j - scaledW a H τ' i j‖ ≤ 1 / (8 * (e.2 - e.1)))
    {x y t : ℝ} (hx : x ∈ Icc e.1 e.2) (hy : y ∈ Icc e.1 e.2) (ht : t ∈ Icc e.1 e.2) (hxy : x ≤ y) :
    ‖relX a (y/H) i j - relX a (x/H) i j - (y-x) • scaledW a H t i j‖ ≤
      (y-x)/(8*(e.2-e.1)) := by
  rw [fast_relX_integral p a ha hH hs i j (retained_time_mem he hx) (retained_time_mem he hy) hxy]
  have hW : IntervalIntegrable (fun u => scaledW a H u i j) volume x y := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hxy]
    exact (((StressChord.path_regularity p a ha hH hs i).2.2.2.2).sub
      ((StressChord.path_regularity p a ha hH hs j).2.2.2.2)).mono
        (Icc_subset_Icc (retained_time_mem he hx).1 (retained_time_mem he hy).2)
  rw [← intervalIntegral.integral_const, ← intervalIntegral.integral_sub hW (intervalIntegrable_const)]
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a:=x) (b:=y)
    (f:=fun u => scaledW a H u i j-scaledW a H t i j)
    (C:=1/(8*(e.2-e.1))) (by
      intro u hu
      rw [uIoc_of_le hxy] at hu
      exact hosc u ⟨hx.1.trans hu.1.le,hu.2.trans hy.2⟩ t ht)
  rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at hh
  simpa [div_eq_mul_inv,mul_comm] using hh

/-- Exact Euclidean chord identity. -/
theorem fast_chord_norm_sq (x y : Pos) (u : ℝ) (h : u ∈ Icc 0 1) :
    ‖(1-u) • x + u • y‖^2 =
      (1-u)*‖x‖^2+u*‖y‖^2-u*(1-u)*‖y-x‖^2 := by
  rw [norm_add_sq_real,norm_smul,norm_smul,real_inner_smul_left,real_inner_smul_right,
    Real.norm_of_nonneg (by linarith [h.2]),Real.norm_of_nonneg h.1,norm_sub_sq_real,real_inner_comm y x]
  ring

/-- Pure geometry: near-constant velocity and a deep excursion force the endpoint displacement
to be at least 5/8. The interpolation error is bounded by 1/8. -/
theorem fast_chord_long (x y z : Pos) (rho u : ℝ) (hr : 1/2 ≤ rho)
    (hu : u ∈ Icc 0 1) (hx : ‖x‖ = rho) (hy : ‖y‖ = rho) (hz : ‖z‖ ≤ rho/2)
    (he : ‖z-((1-u) • x+u • y)‖ ≤ 1/8) : 5/8 ≤ ‖y-x‖ := by
  have hn : ‖(1-u) • x+u • y‖ ≤ 3*rho/4 := by
    have h := norm_sub_le z (z-((1-u) • x+u • y))
    have eq : z-(z-((1-u) • x+u • y)) = (1-u) • x+u • y := by abel
    rw [eq] at h
    linarith
  have hsq := fast_chord_norm_sq x y u hu
  rw [hx,hy] at hsq
  have hbound : ‖(1-u) • x+u • y‖^2 ≤ (3*rho/4)^2 := pow_le_pow_left₀ (norm_nonneg _) hn _
  have hu4 : u*(1-u) ≤ 1/4 := by nlinarith [sq_nonneg (u-1/2)]
  have hprod := mul_le_mul_of_nonneg_right hu4 (sq_nonneg ‖y-x‖)
  have hr2 : (1/2:ℝ)^2 ≤ rho^2 := pow_le_pow_left₀ (by norm_num) hr _
  have hnorm2 : (5/8:ℝ)^2 ≤ ‖y-x‖^2 := by nlinarith
  exact (pow_le_pow_iff_left₀ (by norm_num) (norm_nonneg _) two_ne_zero).1 hnorm2

/-- P3.4: full two-sided geometry, using both endpoints of the excursion rather than
the one-sided depth estimate. -/
theorem speed_geometry_of_osc {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s rho : ℝ) (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (hrho : rho ∈ Icc (1 / 2 : ℝ) 1)
    (i j : Fin n) (e : ℝ × ℝ) (hij : i ≠ j) (he : retainedExcursion a H s rho i j e)
    (hosc : ∀ τ ∈ Icc e.1 e.2, ∀ τ' ∈ Icc e.1 e.2,
      ‖scaledW a H τ i j - scaledW a H τ' i j‖ ≤ 1 / (8 * (e.2 - e.1))) :
    ∀ τ ∈ Icc e.1 e.2, 1 / ((17 / 8) * (e.2 - e.1)) ≤ ‖scaledW a H τ i j‖ ∧
      ‖scaledW a H τ i j‖ ≤ (17 / 8) / (e.2 - e.1) ∧ ‖scaledW a H τ i j‖ ≤ 2 := by
  have hlt := he.1.2.1
  let d := e.2-e.1
  have hd : 0 < d := sub_pos.mpr hlt
  have ha' : e.1 ∈ Icc e.1 e.2 := ⟨le_rfl,hlt.le⟩
  have hb' : e.2 ∈ Icc e.1 e.2 := ⟨hlt.le,le_rfl⟩
  obtain ⟨m,hm,hrm⟩ := he.1.2.2.2.2.2.2
  have hm' : m ∈ Icc e.1 e.2 := ⟨hm.1.le,hm.2.le⟩
  let x := relX a (e.1/H) i j
  let y := relX a (e.2/H) i j
  let z := relX a (m/H) i j
  let w := scaledW a H e.1 i j
  let u := (m-e.1)/d
  have hu : u ∈ Icc 0 1 := ⟨div_nonneg (by linarith [hm.1]) hd.le,(div_le_one hd).2 (by dsimp [d]; linarith [hm.2])⟩
  have hud : u*d = m-e.1 := div_mul_cancel₀ _ hd.ne'
  have hx : ‖x‖ = rho := he.1.2.2.2.1
  have hy : ‖y‖ = rho := he.1.2.2.2.2.1
  have hz : ‖z‖ ≤ rho/2 := hrm.le
  have he1 : ‖z-x-(m-e.1) • w‖ ≤ (m-e.1)/(8*d) :=
    fast_relX_error p a ha hH hs i j e he hosc ha' hm' ha' hm.1.le
  have he2 : ‖y-z-(e.2-m) • w‖ ≤ (e.2-m)/(8*d) :=
    fast_relX_error p a ha hH hs i j e he hosc hm' hb' ha' hm.2.le
  have hident : z-((1-u) • x+u • y) =
      (1-u) • (z-x-(m-e.1) • w) - u • (y-z-(e.2-m) • w) := by
    have heq : (1-u)*(m-e.1) = u*(e.2-m) := by dsimp [d] at hud; nlinarith [hud]
    rw [smul_sub,smul_sub,smul_sub,smul_sub,smul_smul,smul_smul,heq]
    module
  have herr : ‖z-((1-u) • x+u • y)‖ ≤ 1/8 := by
    rw [hident]
    calc
      _ ≤ ‖(1-u) • (z-x-(m-e.1) • w)‖ + ‖u • (y-z-(e.2-m) • w)‖ := norm_sub_le _ _
      _ ≤ (1-u)*((m-e.1)/(8*d))+u*((e.2-m)/(8*d)) := by
        rw [norm_smul,norm_smul,Real.norm_of_nonneg (by linarith [hu.2]),Real.norm_of_nonneg hu.1]
        exact add_le_add (mul_le_mul_of_nonneg_left he1 (by linarith [hu.2])) (mul_le_mul_of_nonneg_left he2 hu.1)
      _ ≤ 1/8 := by
        apply (le_div_iff₀ (show 0 < (8:ℝ) by norm_num)).2
        have hm0 : 0 ≤ m-e.1 := sub_nonneg.mpr hm.1.le
        have hm1 : 0 ≤ e.2-m := sub_nonneg.mpr hm.2.le
        have hh1 := mul_le_of_le_one_left (div_nonneg hm0 (by positivity : 0 ≤ 8*d)) (show 1-u ≤ 1 by linarith [hu.1])
        have hh2 := mul_le_of_le_one_left (div_nonneg hm1 (by positivity : 0 ≤ 8*d)) hu.2
        have hsum : (m-e.1)/(8*d)+(e.2-m)/(8*d)=1/8 := by
          rw [←add_div]
          have hsum : m-e.1+(e.2-m)=d := by dsimp [d]; ring
          rw [hsum]
          field_simp
        linarith
  have hdisp := fast_chord_long x y z rho u hrho.1 hu hx hy hz herr
  have hdisp' : ‖y-x‖ ≤ 2 := by linarith [norm_sub_le y x,hx,hy,hrho.2]
  have hspeed (τ : ℝ) (hτ : τ ∈ Icc e.1 e.2) :
      1/2 ≤ d*‖scaledW a H τ i j‖ ∧ d*‖scaledW a H τ i j‖ ≤ 17/8 := by
    have herror : ‖y-x-d • scaledW a H τ i j‖ ≤ 1/8 := by
      have h := fast_relX_error p a ha hH hs i j e he hosc ha' hb' hτ hlt.le
      change ‖y-x-d • scaledW a H τ i j‖ ≤ d/(8*d) at h
      convert h using 1
      field_simp
    have hnorm := abs_norm_sub_norm_le (y-x) (d • scaledW a H τ i j)
    rw [norm_smul,Real.norm_of_nonneg hd.le] at hnorm
    constructor <;> linarith [(abs_le.mp (hnorm.trans herror)).1,(abs_le.mp (hnorm.trans herror)).2]
  have hd' : 1/2 ≤ d := by
    have hW0 := he.2.1
    exact (hspeed e.1 ha').1.trans (mul_le_of_le_one_right hd.le hW0)
  intro τ hτ
  have h := hspeed τ hτ
  refine ⟨?_,?_,?_⟩
  · apply (div_le_iff₀ (by positivity : 0 < (17/8:ℝ)*d)).2
    calc
      (1:ℝ) ≤ (17/8)*(1/2) := by norm_num
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left h.1 (by norm_num : 0 ≤ (17/8:ℝ))]
  · exact (le_div_iff₀ hd).2 (by simpa [mul_comm] using h.2)
  · have hdiff := hosc τ hτ e.1 ha'
    have hsmall : 1/(8*d) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    have hnorm := norm_sub_norm_le (scaledW a H τ i j) (scaledW a H e.1 i j)
    linarith [he.2.1,hdiff.trans hsmall]

/-- P3 wrapper, unchanged frozen signature. Imported at the shared declaration after the
definitions-only split coordinated with W2. -/
theorem fast_speed_geometry_checked :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    StressData p a → p.sigma ≤ 1/2 → ∀ H s rho, speedScale p H →
    s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 → ∀ (i j : Fin n) (e : ℝ × ℝ),
    i ≠ j → retainedExcursion a H s rho i j e → fastPassage p a H c i j e →
    fastExteriorGood a H c i j e →
    (∀ τ ∈ Icc e.1 e.2, 1/(C*(e.2-e.1)) ≤ ‖scaledW a H τ i j‖ ∧
      ‖scaledW a H τ i j‖ ≤ C/(e.2-e.1) ∧ ‖scaledW a H τ i j‖ ≤ 2) ∧
    (∀ τ τ' : ℝ, τ ∈ Icc e.1 e.2 → τ' ∈ Icc e.1 e.2 →
      ‖scaledW a H τ i j-scaledW a H τ' i j‖ ≤ 1/(8*(e.2-e.1))) := by
  obtain ⟨C₁,hC₁,hbound⟩ := fast_osc_bound
  let c := min 1 (1/(8*C₁))
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c,17/8,hc,min_le_left _ _,by norm_num,?_⟩
  intro n p a ha hσ H s rho hH hs hrho i j e hij he hfast hext
  have hd : 0 < e.2-e.1 := sub_pos.mpr he.1.2.1
  have hc' : C₁*c ≤ 1/8 := by
    have h : c ≤ 1/(8*C₁) := min_le_right _ _
    calc
      _ ≤ C₁*(1/(8*C₁)) := mul_le_mul_of_nonneg_left h hC₁.le
      _ = _ := by field_simp
  have hosc (τ : ℝ) (ht : τ ∈ Icc e.1 e.2) (τ' : ℝ) (ht' : τ' ∈ Icc e.1 e.2) :
      ‖scaledW a H τ i j-scaledW a H τ' i j‖ ≤ 1/(8*(e.2-e.1)) := by
    refine (hbound p a ha hσ H s rho c hH hs hrho hc i j e hij he hfast hext τ ht τ' ht').trans ?_
    calc
      _ ≤ (1/8)/(e.2-e.1) := div_le_div_of_nonneg_right hc' hd.le
      _ = _ := by field_simp
  exact ⟨speed_geometry_of_osc p a ha H s rho hH hs hrho i j e hij he hosc,fun τ τ' ht ht' => hosc τ ht τ' ht'⟩

end RepulsiveChaos
