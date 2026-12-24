module
public import ThermalChaos.Paths.Force.Replacement

@[expose] public section
namespace ThermalChaos.PathsProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem rowDistance_meas (g : Geometry) (x : Position g) :
    Measurable (fun y : Position g=>distance g x.val y.val) := by
  have he : (fun y : Position g=>distance g x.val y.val)=(fun y=>distance g (x.val-y.val) 0) := by funext y;cases g <;> simp [distance]
  rw [he]
  exact (StopProofs.ballDistance_meas g).comp (measurable_const.sub measurable_subtype_coe)

theorem all_ball_mass_aux {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (r : α→ℝ) (C : ℝ) (hC : 0<C)
    (hs : ∀ b>0,b≤1/2→μ {y | r y≤b}≤ENNReal.ofReal (C*b^3)) :
    ∀ b>0,μ {y | r y≤b}≤ENNReal.ofReal (max C 8*b^3) := by
  intro b hb
  by_cases h : b≤1/2
  · exact (hs b hb h).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  · have hb1 : 1/2≤b := le_of_not_ge h
    have hD8 : (8:ℝ)≤max C 8 := le_max_right _ _
    have hCube := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) hb1 3
    calc
      _≤μ univ := measure_mono (subset_univ _)
      _=1 := measure_univ
      _≤_ := by
        rw [←ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        nlinarith [mul_le_mul_of_nonneg_right hD8 (pow_nonneg hb.le 3),hCube]

theorem force_ball_mass (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0<Cρ) :
    ∃ C : ℝ,0<C ∧ ∀ ρ,probabilityDensity g Cρ ρ→∀ (b : ℝ),0<b→∀ x : Position g,
      mu g ρ {y | distance g x.val y.val≤b}≤ENNReal.ofReal (C*b^3) := by
  obtain ⟨C,hC,hb⟩ := StopProofs.ball_integral g hg Cρ hCρ 0 (by norm_num) (by norm_num)
  refine ⟨max C 8,hC.trans_le (le_max_left _ _),?_⟩
  intro ρ hρ b hb0 x
  letI := EquilibriumProofs.mu_probability_proof g Cρ ρ hρ
  apply all_ball_mass_aux (mu g ρ) (fun y : Position g=>distance g x.val y.val) C hC ?_ b hb0
  intro d hd hd'
  have hh := hb ρ hρ d hd hd' x
  have he : (fun y : Position g=>ENNReal.ofReal (distance g x.val y.val ^ (-(0:ℝ))))=fun _=>1 := by
    funext y
    simp only [neg_zero,Real.rpow_zero,ENNReal.ofReal_one]
  have hm : MeasurableSet {y : Position g|distance g x.val y.val≤d} := measurableSet_le (rowDistance_meas g x) measurable_const
  rw [he,lintegral_indicator_const hm,one_mul] at hh
  have hpow : d^((3:ℝ)-0)=d^3 := by rw [sub_zero]; exact Real.rpow_natCast d 3
  rwa [hpow] at hh

/-- The sharp inverse fourth-power tail from a cubic ball bound. -/
theorem radial_tail_four_aux {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (r : α→ℝ) (hr : Measurable r) (B : ℝ) (hB : 0<B)
    (hball : ∀ b>0, μ {y | r y≤b}≤ENNReal.ofReal (B*b^3))
    (d : ℝ) (hd : 0<d) :
    ∫⁻ y, (if d≤r y then (ENNReal.ofReal ((r y)^4))⁻¹ else 0) ∂μ≤
      ENNReal.ofReal (16*B/d) := by
  classical
  let b := fun n : ℕ=>d*(2:ℝ)^n
  have hb (n : ℕ) : 0<b n := by unfold b;positivity
  let F := fun n : ℕ=>{y : α | r y≤b (n+1)}.indicator (fun _=>(ENNReal.ofReal ((b n)^4))⁻¹)
  have hFm (n : ℕ) : Measurable (F n) := measurable_const.indicator (measurableSet_le hr measurable_const)
  have hpt (y : α) :
      (if d≤r y then (ENNReal.ofReal ((r y)^4))⁻¹ else 0)≤∑' n,F n y := by
    by_cases hy : d≤r y
    · rw [if_pos hy]
      obtain ⟨n,hn1,hn2⟩ := exists_nat_pow_near (show 1≤r y/d by simpa using (le_div_iff₀ hd).mpr (by simpa only [one_mul] using hy))
        (show (1:ℝ)<2 by norm_num)
      have hleft : b n≤r y := by
        unfold b
        have h := (le_div_iff₀ hd).mp hn1
        linarith
      have hright : r y≤b (n+1) := by
        unfold b
        have h := (div_lt_iff₀ hd).mp hn2
        linarith
      refine le_trans ?_ (ENNReal.le_tsum n)
      unfold F
      rw [indicator_of_mem hright]
      exact ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hb n).le hleft 4))
    · rw [if_neg hy]
      exact zero_le
  have hsum (n : ℕ) : (∫⁻ y,F n y ∂μ)≤ENNReal.ofReal (8*B/d)*(2⁻¹ : ℝ≥0∞)^n := by
    have hset : MeasurableSet {y : α | r y≤b (n+1)} := measurableSet_le hr measurable_const
    unfold F
    rw [lintegral_indicator_const hset]
    calc
      _≤(ENNReal.ofReal ((b n)^4))⁻¹*ENNReal.ofReal (B*(b (n+1))^3) := by gcongr; exact hball _ (hb (n+1))
      _=_ := by
        have htwo : (2:ℝ≥0∞)⁻¹=ENNReal.ofReal ((2:ℝ)⁻¹) := by rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
        rw [←ENNReal.ofReal_inv_of_pos (by positivity : 0<(b n)^4),←ENNReal.ofReal_mul (by positivity),
          htwo,←ENNReal.ofReal_pow (by norm_num : 0≤(2:ℝ)⁻¹),←ENNReal.ofReal_mul (by positivity)]
        congr 1
        unfold b
        rw [pow_succ,inv_pow]
        field_simp
        ring
  change (∫⁻ y,(if d≤r y then (ENNReal.ofReal ((r y)^4))⁻¹ else 0) ∂μ)≤_
  calc
    _≤∫⁻ y,∑' n,F n y ∂μ := lintegral_mono hpt
    _=∑' n,∫⁻ y,F n y ∂μ := lintegral_tsum (fun n=>(hFm n).aemeasurable)
    _≤∑' n,ENNReal.ofReal (8*B/d)*(2⁻¹ : ℝ≥0∞)^n := ENNReal.tsum_le_tsum hsum
    _=_ := by rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric_two,←ENNReal.ofReal_ofNat,
        ←ENNReal.ofReal_mul (by positivity)];congr 1;ring

theorem radial_tail_four (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0<Cρ) :
    ∃ C : ℝ,0<C ∧ ∀ ρ,probabilityDensity g Cρ ρ→∀ d>0,∀ x : Position g,
      ∫⁻ y, (if d≤distance g x.val y.val then (ENNReal.ofReal ((distance g x.val y.val)^4))⁻¹ else 0) ∂mu g ρ≤
        ENNReal.ofReal (C/d) := by
  obtain ⟨B,hB,hball⟩ := force_ball_mass g hg Cρ hCρ
  refine ⟨16*B,by positivity,?_⟩
  intro ρ hρ d hd x
  let r := fun y : Position g=>distance g x.val y.val
  have hm : Measurable r := rowDistance_meas g x
  have hc (b : ℝ) (hb : 0<b) : mu g ρ {y | r y≤b}≤ENNReal.ofReal (B*b^3) := hball ρ hρ b hb x
  have hh := radial_tail_four_aux (mu g ρ) r hm B hB hc d hd
  change (∫⁻ y,(if d≤r y then (ENNReal.ofReal (r y^4))⁻¹ else 0) ∂mu g ρ)≤ENNReal.ofReal (16*B/d)
  exact hh

end ThermalChaos.PathsProofs
