module
public import RepulsiveChaos.Fast.Impact.ImpactAC
public import RepulsiveChaos.Fast.Impact.Variation

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set

theorem fast_impact_bddAbove {n : ℕ} (a : StressPaths n) (H s rho : ℝ) (i j : Fin n) (e : ℝ × ℝ)
    (he : retainedExcursion a H s rho i j e)
    (hω : ∀ τ ∈ Icc e.1 e.2, ‖fastDirection a H τ i j‖ = 1) :
    BddAbove ((fun τ => crossNorm (relX a (τ/H) i j) (fastDirection a H τ i j)) '' Icc e.1 e.2) := by
  refine ⟨rho,?_⟩
  rintro _ ⟨τ,hτ,rfl⟩
  exact (crossNorm_le_norm _ _ (hω τ hτ)).trans (retained_radius_le he τ hτ)

theorem fast_impact_nonneg {n : ℕ} (a : StressPaths n) (H s rho : ℝ) (i j : Fin n) (e : ℝ × ℝ)
    (he : retainedExcursion a H s rho i j e)
    (hω : ∀ τ ∈ Icc e.1 e.2, ‖fastDirection a H τ i j‖ = 1) :
    0 ≤ impactParameter a H i j e := by
  exact (crossNorm_nonneg _ _).trans (le_csSup (fast_impact_bddAbove a H s rho i j e he hω)
    ⟨e.1,⟨le_rfl,he.1.2.1.le⟩,rfl⟩)

theorem fast_sine_symm (x y : Pos) : sineAngle x y = sineAngle y x := by
  unfold sineAngle
  rw [real_inner_comm x y]

/-- P4.6: two endpoint rotations charged to impact plus direction variation. -/
theorem excursionDirection_le {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s rho C : ℝ) (hH : 0 < H) (hs : s ∈ Icc 0 p.T) (hrho : rho ∈ Icc (1 / 2 : ℝ) 1) (hC : 1 ≤ C)
    (i j : Fin n) (hij : i ≠ j) (e : ℝ × ℝ) (he : retainedExcursion a H s rho i j e)
    (hv : ∀ τ ∈ Icc e.1 e.2, 1 / (C * (e.2 - e.1)) ≤ ‖scaledW a H τ i j‖) :
    excursionDirection a H i j e ≤
      4 * impactParameter a H i j e +
        ∫ τ in Icc e.1 e.2, ‖deriv (fun u => fastDirection a H u i j) τ‖ := by
  obtain ⟨_,hω,_,hvar⟩ := fastDirection_regular p a ha H s rho C hH hs hrho hC i j hij e he hv
  let B := impactParameter a H i j e
  let ω (τ : ℝ) := fastDirection a H τ i j
  let N (τ : ℝ) := scaledN a H τ i j
  have ha' : e.1 ∈ Icc e.1 e.2 := ⟨le_rfl,he.1.2.1.le⟩
  have hb' : e.2 ∈ Icc e.1 e.2 := ⟨he.1.2.1.le,le_rfl⟩
  have hρ : 0 < rho := by linarith [hrho.1]
  have hN (τ : ℝ) (hτ : scaledR a H τ i j = rho) : ‖N τ‖ = 1 := by
    dsimp [N,scaledN,relN]
    change ‖(scaledR a H τ i j)⁻¹ • relX a (τ/H) i j‖ = 1
    rw [norm_smul,show ‖relX a (τ/H) i j‖ = scaledR a H τ i j from rfl,hτ,
      Real.norm_of_nonneg (inv_nonneg.mpr hρ.le),inv_mul_cancel₀ hρ.ne']
  have haN := hN e.1 he.1.2.2.2.1
  have hbN := hN e.2 he.1.2.2.2.2.1
  have hBd := fast_impact_bddAbove a H s rho i j e he hω
  have hB := fast_impact_nonneg a H s rho i j e he hω
  have hangle (t : ℝ) (ht : t ∈ Icc e.1 e.2) (hr : scaledR a H t i j = rho) :
      sineAngle (N t) (ω t) ≤ 2*B := by
    rw [← crossNorm_facts.2.2.1 _ _ (hN t hr) (hω t ht)]
    have hdef : N t = rho⁻¹ • relX a (t/H) i j := by dsimp [N,scaledN,relN]; rw [show relR a (t/H) i j = rho from hr]
    rw [hdef,crossNorm_symm,crossNorm_smul_right,abs_of_nonneg (inv_nonneg.mpr hρ.le),crossNorm_symm]
    have hh : crossNorm (relX a (t/H) i j) (ω t) ≤ B := le_csSup hBd ⟨t,ht,rfl⟩
    have hinv : rho⁻¹ ≤ 2 := (inv_le_comm₀ hρ (by norm_num)).2 (by norm_num; exact hrho.1)
    exact (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hρ.le)).trans (mul_le_mul_of_nonneg_right hinv hB)
  have h1 := hangle e.1 ha' he.1.2.2.2.1
  have h2 := hangle e.2 hb' he.1.2.2.2.2.1
  have ht1 := (sine_triangle haN (hω e.1 ha') hbN).1
  have ht2 := (sine_triangle (hω e.1 ha') (hω e.2 hb') hbN).1
  have ht3 := (sine_triangle (hω e.1 ha') (hω e.2 hb') hbN).2
  rw [fast_sine_symm (ω e.2) (N e.2)] at ht2
  have hvar' : sineAngle (ω e.1) (ω e.2) ≤ ∫ τ in Icc e.1 e.2, ‖deriv ω τ‖ := by
    rw [norm_sub_rev] at ht3
    exact ht3.trans hvar
  change crossNorm (N e.1) (N e.2) ≤ _
  rw [crossNorm_facts.2.2.1 _ _ haN hbN]
  change sineAngle (N e.1) (N e.2) ≤ 4*B+∫ τ in Icc e.1 e.2, ‖deriv ω τ‖
  linarith

/-- P4.7: the minimum separation is attained at an interior extremum. -/
theorem min_radius_le_impact {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s rho C : ℝ) (hH : 0 < H) (hs : s ∈ Icc 0 p.T) (hrho : rho ∈ Icc (1 / 2 : ℝ) 1) (hC : 1 ≤ C)
    (i j : Fin n) (hij : i ≠ j) (e : ℝ × ℝ) (he : retainedExcursion a H s rho i j e)
    (hv : ∀ τ ∈ Icc e.1 e.2, 1 / (C * (e.2 - e.1)) ≤ ‖scaledW a H τ i j‖) :
    (∃ τ₀ ∈ Icc e.1 e.2, scaledR a H τ₀ i j ≤ impactParameter a H i j e) ∧
    BddAbove ((fun τ => crossNorm (relX a (τ / H) i j) (fastDirection a H τ i j)) '' Icc e.1 e.2) := by
  obtain ⟨hωac,hω,hωae⟩ := fastDirection_regularity_core p a ha H s rho C hH hs hC i j e he hv
  let X (t : ℝ) := relX a (t/H) i j
  let W (t : ℝ) := scaledW a H t i j
  let ω (t : ℝ) := fastDirection a H t i j
  let r (t : ℝ) := ‖X t‖
  have hlt := he.1.2.1
  have hab := hlt.le
  have hBd := fast_impact_bddAbove a H s rho i j e he hω
  obtain ⟨hXac,hXd,hWc⟩ := fast_relX_regularity p a ha H s hH hs i j
  have hXa : AbsolutelyContinuousOnInterval X e.1 e.2 := hXac.mono (by
    rw [uIcc_of_le hab,uIcc_of_le (mul_nonneg hH.le hs.1)]; exact retained_time_mem he)
  have hrc : ContinuousOn r (Icc e.1 e.2) := by
    have hh := hXa.continuousOn
    rw [uIcc_of_le hab] at hh
    exact hh.norm
  obtain ⟨t,ht,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hrc
  obtain ⟨m,hm,hrm⟩ := he.1.2.2.2.2.2.2
  have hrt : r t < rho/2 := (hmin (Ioo_subset_Icc_self hm)).trans_lt hrm
  have hρ : 0 < rho := by linarith [hrho.1]
  have ht' : t ∈ Ioo e.1 e.2 := by
    refine ⟨lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_⟩
    · intro h
      rw [← h] at hrt
      have hz : r e.1 = rho := he.1.2.2.2.1
      linarith
    · intro h
      rw [h] at hrt
      have hz : r e.2 = rho := he.1.2.2.2.2.1
      linarith
  have hlocal : IsLocalMin (fun u => ‖X u‖^2) t := by
    filter_upwards [Icc_mem_nhds ht'.1 ht'.2] with u hu
    exact pow_le_pow_left₀ (norm_nonneg _) (hmin hu) 2
  have hX := hXd t ⟨he.1.1.trans_lt ht'.1,ht'.2.trans_le he.1.2.2.1⟩
  change HasDerivAt X (W t) t at hX
  have hz := hlocal.hasDerivAt_eq_zero hX.norm_sq
  have horth : inner ℝ (X t) (W t) = 0 := by linarith
  have hωorth : inner ℝ (X t) (ω t) = 0 := by
    dsimp [ω,fastDirection]
    rw [real_inner_smul_right]
    change ‖W t‖⁻¹ * inner ℝ (X t) (W t) = _
    rw [horth,mul_zero]
  refine ⟨⟨t,ht,?_⟩,hBd⟩
  change ‖X t‖ ≤ impactParameter a H i j e
  have hg : crossNorm (X t) (ω t) = ‖X t‖ := by
    rw [crossNorm_residual _ _ (hω t ht),hωorth,zero_smul,sub_zero]
  rw [← hg]
  exact le_csSup hBd ⟨t,ht,rfl⟩

end RepulsiveChaos
