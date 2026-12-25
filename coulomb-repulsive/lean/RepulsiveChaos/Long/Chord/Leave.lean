module

public import RepulsiveChaos.Long.ChordLength

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal
open Classical

/-- Weight factor (L8): for `0 ≤ r ≤ 1/4`, `(1+r)^{-3} ≥ 1/2`. -/
theorem weight_factor_ge {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1/4) :
    (1/2 : ℝ) ≤ (1+r)^(-3:ℝ) := by
  rw [show (-3:ℝ) = -((3:ℕ):ℝ) by norm_num, Real.rpow_neg (by linarith), Real.rpow_natCast,
    inv_eq_one_div]
  have hp : (0:ℝ) < (1+r)^3 := by positivity
  rw [le_div_iff₀ hp]
  nlinarith [sq_nonneg r, mul_nonneg h0 h0]

/-- Diameter bound (L8 geometry): if the chord of `X` on `[b,d]` is within `δ` of `X`, and an
endpoint `e` has `‖X e‖ ≥ 1/4`, then the set of `y ∈ [b,d]` with `‖X y‖ ≤ ρ` has measure at most
`16 (ρ+δ) (d-b)`. -/
theorem chord_geom_volume {X : ℝ → Pos} {b d δ ρ : ℝ} (hbd : b < d)
    (hA : ∀ t ∈ Icc b d, ‖X t - ((1 - (t-b)/(d-b)) • X b + ((t-b)/(d-b)) • X d)‖ ≤ δ)
    (hρ : 0 ≤ ρ) (hsm : ρ + δ ≤ 1/8) {e : ℝ} (he : e = b ∨ e = d) (he4 : 1/4 ≤ ‖X e‖)
    (P : Set ℝ) (hP : ∀ y ∈ P, y ∈ Icc b d ∧ ‖X y‖ ≤ ρ) :
    volume P ≤ ENNReal.ofReal (16*(ρ+δ)*(d-b)) := by
  have hL : 0 < d - b := by linarith
  have hnxpos : 0 < ‖X e‖ := by linarith
  set nx := ‖X e‖ with hnx
  set E : Pos := nx⁻¹ • X e with hE
  have hEn : ‖E‖ = 1 := by
    rw [hE, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hnxpos, inv_mul_cancel₀ hnxpos.ne']
  have hqe : inner ℝ (X e) E = nx := by
    rw [hE, real_inner_smul_right, real_inner_self_eq_norm_sq, ← hnx]
    field_simp
  set κ : ℝ := inner ℝ (X d - X b) E with hκ
  set q : ℝ → ℝ := fun y => inner ℝ ((1 - (y-b)/(d-b)) • X b + ((y-b)/(d-b)) • X d) E with hq
  have hAe : ((1 - (e-b)/(d-b)) • X b + ((e-b)/(d-b)) • X d) = X e := by
    rcases he with h | h
    · rw [h]; simp
    · rw [h]; simp [div_self hL.ne']
  have hqe' : q e = nx := by
    simp only [hq]; rw [hAe, hqe]
  have hdiffq : ∀ y1 y2 : ℝ, q y1 - q y2 = ((y1-b)/(d-b) - (y2-b)/(d-b)) * κ := by
    intro y1 y2
    simp only [hq, hκ]
    have hv : ((1 - (y1-b)/(d-b)) • X b + ((y1-b)/(d-b)) • X d) -
        ((1 - (y2-b)/(d-b)) • X b + ((y2-b)/(d-b)) • X d) =
        ((y1-b)/(d-b) - (y2-b)/(d-b)) • (X d - X b) := by module
    rw [← inner_sub_left, hv, real_inner_smul_left]
  have hqP : ∀ y ∈ P, |q y| ≤ ρ + δ := by
    intro y hy
    obtain ⟨hyI, hyn⟩ := hP y hy
    have hsplit : q y = inner ℝ (X y) E + inner ℝ ((1 - (y-b)/(d-b)) • X b +
        ((y-b)/(d-b)) • X d - X y) E := by
      simp only [hq]; rw [inner_sub_left]; ring
    have h1 : |inner ℝ (X y) E| ≤ ρ :=
      (abs_real_inner_le_norm _ _).trans (by rw [hEn, mul_one]; exact hyn)
    have h2 : |inner ℝ ((1 - (y-b)/(d-b)) • X b + ((y-b)/(d-b)) • X d - X y) E| ≤ δ := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [hEn, mul_one, norm_sub_rev]
      exact hA y hyI
    rw [hsplit]
    have := abs_add_le (inner ℝ (X y) E) (inner ℝ ((1 - (y-b)/(d-b)) • X b +
        ((y-b)/(d-b)) • X d - X y) E)
    linarith
  have hκbound : ∀ y ∈ P, 1/8 ≤ |κ| := by
    intro y hy
    have hyI := (hP y hy).1
    have hs1 : |(y-b)/(d-b) - (e-b)/(d-b)| ≤ 1 := by
      have hsy0 : 0 ≤ (y-b)/(d-b) := div_nonneg (by linarith [hyI.1]) hL.le
      have hsy1 : (y-b)/(d-b) ≤ 1 := by
        rw [div_le_one hL]; linarith [hyI.2]
      have hse0 : 0 ≤ (e-b)/(d-b) := by
        rcases he with h | h
        · rw [h]; simp
        · exact div_nonneg (by linarith) hL.le
      have hse1 : (e-b)/(d-b) ≤ 1 := by
        rcases he with h | h
        · rw [h, sub_self, zero_div]; norm_num
        · rw [h, div_self hL.ne']
      rw [abs_le]; constructor <;> linarith
    have hq1 := hqP y hy
    have hq2 : |q e - q y| ≥ 1/8 := by
      rw [hqe']
      have := abs_sub_abs_le_abs_sub nx (q y)
      rw [abs_of_pos (by linarith : (0:ℝ) < nx)] at this
      linarith [le_abs_self (q y), neg_abs_le (q y), he4]
    have hdq : q e - q y = ((e-b)/(d-b) - (y-b)/(d-b)) * κ := hdiffq e y
    rw [hdq, abs_mul] at hq2
    have hκ' : |(e-b)/(d-b) - (y-b)/(d-b)| * |κ| ≤ 1 * |κ| :=
      mul_le_mul_of_nonneg_right (by rw [abs_sub_comm]; exact hs1) (abs_nonneg _)
    linarith
  have hpair : ∀ y1 ∈ P, ∀ y2 ∈ P, edist y1 y2 ≤ ENNReal.ofReal (16*(ρ+δ)*(d-b)) := by
    intro y1 h1 y2 h2
    have hk := hκbound y1 h1
    have hdq := hdiffq y1 y2
    have hb : |q y1 - q y2| ≤ 2*(ρ+δ) := by
      have a1 := hqP y1 h1
      have a2 := hqP y2 h2
      have := abs_sub (q y1) (q y2)
      linarith
    rw [hdq, abs_mul] at hb
    have hsd : |(y1-b)/(d-b) - (y2-b)/(d-b)| ≤ 16*(ρ+δ) := by
      have hκpos : 0 < |κ| := by linarith
      nlinarith [abs_nonneg ((y1-b)/(d-b) - (y2-b)/(d-b))]
    have hyd : |y1 - y2| ≤ 16*(ρ+δ)*(d-b) := by
      have e1 : (y1-b)/(d-b) - (y2-b)/(d-b) = (y1 - y2)/(d-b) := by ring
      rw [e1, abs_div, abs_of_pos hL, div_le_iff₀ hL] at hsd
      linarith
    rw [edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal hyd
  refine (Real.volume_le_diam P).trans ?_
  exact Metric.ediam_le_iff.2 (fun x hx y hy => hpair x hx y hy)

/-- Lower mass on a subinterval (L8): a constant lower bound on `J ⊆ C`. -/
theorem lint_lower_J {f : ℝ → ℝ} (hf : Measurable f) {C J : Set ℝ} (hJC : J ⊆ C)
    {c : ℝ} (hc0 : 0 ≤ c) (hc : ∀ y ∈ J, c ≤ f y) :
    ENNReal.ofReal c * volume J ≤ ∫⁻ y in C, ENNReal.ofReal (f y) := by
  calc ENNReal.ofReal c * volume J = ∫⁻ _ in J, ENNReal.ofReal c := by rw [setLIntegral_const]
    _ ≤ ∫⁻ y in J, ENNReal.ofReal (f y) :=
        setLIntegral_mono hf.ennreal_ofReal (fun y hy => ENNReal.ofReal_le_ofReal (hc y hy))
    _ ≤ ∫⁻ y in C, ENNReal.ofReal (f y) := lintegral_mono_set hJC

/-- Weight lower bound on a component (L8): for `C = (b,d) ⊆ [-1,1]` with `0 ≤ r ≤ 1/4` on `C`,
there is `M ≥ 0` dominating `1-|y|` on `C`, and the weighted mass of `C` is at least
`(d-b) M/8`. -/
theorem comp_weight_lower {r : ℝ → ℝ} (hr : Measurable r) {b d : ℝ} (hb : -1 ≤ b) (hbd : b < d)
    (hd : d ≤ 1) (hr0 : ∀ y ∈ Ioo b d, 0 ≤ r y) (hr1 : ∀ y ∈ Ioo b d, r y ≤ 1/4) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ y ∈ Ioo b d, 1 - |y| ≤ M) ∧
      ENNReal.ofReal ((d-b)*M/8) ≤ ∫⁻ y in Ioo b d, ENNReal.ofReal ((1-|y|)*(1+r y)^(-3:ℝ)) := by
  have hf : Measurable (fun y : ℝ => (1-|y|)*(1+r y)^(-3:ℝ)) := by
    fun_prop
  have hfac : ∀ y ∈ Ioo b d, (1/2:ℝ) ≤ (1+r y)^(-3:ℝ) := fun y hy =>
    weight_factor_ge (hr0 y hy) (hr1 y hy)
  by_cases hB : 0 < b
  · -- case B: 0 < b, M = 1 - b, the subinterval is (b, min d ((1+b)/2))
    refine ⟨1 - b, by linarith, fun y hy => ?_, ?_⟩
    · have hy0 : 0 < y := lt_trans hB hy.1
      rw [abs_of_pos hy0]; linarith [hy.1]
    · set J := Ioo b (min d ((1+b)/2)) with hJdef
      have hJC : J ⊆ Ioo b d := by
        intro y hy
        exact ⟨hy.1, lt_of_lt_of_le hy.2 (min_le_left _ _)⟩
      have hc : ∀ y ∈ J, (1-b)/4 ≤ (1-|y|)*(1+r y)^(-3:ℝ) := by
        intro y hy
        have hy0 : 0 < y := lt_trans hB hy.1
        have h2 : y < (1+b)/2 := lt_of_lt_of_le hy.2 (min_le_right _ _)
        have habs : (1-b)/2 ≤ 1 - |y| := by
          rw [abs_of_pos hy0]; linarith
        have hyC := hJC hy
        have := hfac y hyC
        have h0 : 0 ≤ (1-b)/2 := by linarith
        nlinarith
      have hmeas := lint_lower_J hf hJC (c := (1-b)/4) (by linarith) hc
      have hlen : (d-b)/2 ≤ min d ((1+b)/2) - b := by
        apply le_sub_iff_add_le.2
        apply le_min
        · linarith
        · linarith
      rw [hJdef, Real.volume_Ioo] at hmeas
      refine le_trans ?_ hmeas
      rw [← ENNReal.ofReal_mul (by linarith)]
      apply ENNReal.ofReal_le_ofReal
      nlinarith
  by_cases hC : d < 0
  · -- case C: d < 0, M = 1 + d, the subinterval is (max b ((d-1)/2), d)
    refine ⟨1 + d, by linarith, fun y hy => ?_, ?_⟩
    · have hy0 : y < 0 := lt_trans hy.2 hC
      rw [abs_of_neg hy0]; linarith [hy.2]
    · set J := Ioo (max b ((d-1)/2)) d with hJdef
      have hJC : J ⊆ Ioo b d := by
        intro y hy
        exact ⟨lt_of_le_of_lt (le_max_left _ _) hy.1, hy.2⟩
      have hc : ∀ y ∈ J, (1+d)/4 ≤ (1-|y|)*(1+r y)^(-3:ℝ) := by
        intro y hy
        have hy0 : y < 0 := lt_trans hy.2 hC
        have h1 : (d-1)/2 < y := lt_of_le_of_lt (le_max_right _ _) hy.1
        have habs : (1+d)/2 ≤ 1 - |y| := by
          rw [abs_of_neg hy0]; linarith
        have hyC := hJC hy
        have := hfac y hyC
        have h0 : 0 ≤ (1+d)/2 := by linarith
        nlinarith
      have hmeas := lint_lower_J hf hJC (c := (1+d)/4) (by linarith) hc
      have hlen : (d-b)/2 ≤ d - max b ((d-1)/2) := by
        rw [max_def]
        split_ifs <;> linarith
      rw [hJdef, Real.volume_Ioo] at hmeas
      refine le_trans ?_ hmeas
      rw [← ENNReal.ofReal_mul (by linarith)]
      apply ENNReal.ofReal_le_ofReal
      nlinarith
  · -- case A: b ≤ 0 ≤ d, M = 1, the subinterval is (max b (-1/2), min d (1/2))
    have hb0 : b ≤ 0 := not_lt.1 hB
    have hd0 : 0 ≤ d := not_lt.1 hC
    refine ⟨1, by norm_num, fun y hy => ?_, ?_⟩
    · have : 0 ≤ |y| := abs_nonneg y
      linarith
    · set J := Ioo (max b (-1/2)) (min d (1/2)) with hJdef
      have hJC : J ⊆ Ioo b d := by
        intro y hy
        exact ⟨lt_of_le_of_lt (le_max_left _ _) hy.1, lt_of_lt_of_le hy.2 (min_le_left _ _)⟩
      have hc : ∀ y ∈ J, (1/4:ℝ) ≤ (1-|y|)*(1+r y)^(-3:ℝ) := by
        intro y hy
        have h1 : -1/2 < y := lt_of_le_of_lt (le_max_right _ _) hy.1
        have h2 : y < 1/2 := lt_of_lt_of_le hy.2 (min_le_right _ _)
        have habs : (1/2:ℝ) ≤ 1 - |y| := by
          have : |y| ≤ 1/2 := abs_le.2 ⟨by linarith, by linarith⟩
          linarith
        have := hfac y (hJC hy)
        nlinarith
      have hmeas := lint_lower_J hf hJC (c := 1/4) (by norm_num) hc
      have hlen : (d-b)/2 ≤ min d (1/2) - max b (-1/2) := by
        rw [min_def, max_def]
        split_ifs <;> linarith
      rw [hJdef, Real.volume_Ioo] at hmeas
      refine le_trans ?_ hmeas
      rw [← ENNReal.ofReal_mul (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      nlinarith

/-- Structure of a component (L8): the component of `V = (-1,1) ∩ {‖X‖ < 1/4}` through a point
`y0 ∈ V` is an interval `(b,d)` with `-1 ≤ b < d ≤ 1`, and one endpoint `e ∈ {b,d}` has
`‖X e‖ ≥ 1/4`, provided `‖X‖ > 1/4` somewhere in `(-1,1)`. -/
theorem component_structure {X : ℝ → Pos} (hX : Continuous X) {y0 : ℝ}
    (hy0 : y0 ∈ (Ioo (-1:ℝ) 1 ∩ {y | ‖X y‖ < 1/4}))
    (hout : ∃ y ∈ Ioo (-1:ℝ) 1, 1/4 < ‖X y‖) :
    ∃ b d e : ℝ, -1 ≤ b ∧ b < d ∧ d ≤ 1 ∧
      connectedComponentIn (Ioo (-1:ℝ) 1 ∩ {y | ‖X y‖ < 1/4}) y0 = Ioo b d ∧
      (e = b ∨ e = d) ∧ 1/4 ≤ ‖X e‖ ∧ ∀ y ∈ Ioo b d, ‖X y‖ < 1/4 := by
  set V := Ioo (-1:ℝ) 1 ∩ {y | ‖X y‖ < 1/4} with hVdef
  have hVopen : IsOpen V :=
    isOpen_Ioo.inter (isOpen_lt (continuous_norm.comp hX) continuous_const)
  set C := connectedComponentIn V y0 with hCdef
  have hCV : C ⊆ V := connectedComponentIn_subset _ _
  have hy0C : y0 ∈ C := mem_connectedComponentIn hy0
  have hCopen : IsOpen C := hVopen.connectedComponentIn
  have hCord : OrdConnected C := (isPreconnected_connectedComponentIn).ordConnected
  have hCbd : ∀ y ∈ C, -1 < y ∧ y < 1 := fun y hy => (hCV hy).1
  have hne : C.Nonempty := ⟨y0, hy0C⟩
  have hbdd_below : BddBelow C := ⟨-1, fun y hy => (hCbd y hy).1.le⟩
  have hbdd_above : BddAbove C := ⟨1, fun y hy => (hCbd y hy).2.le⟩
  set b := sInf C with hbdef
  set d := sSup C with hddef
  have hb_le : ∀ y ∈ C, b ≤ y := fun y hy => csInf_le hbdd_below hy
  have hd_ge : ∀ y ∈ C, y ≤ d := fun y hy => le_csSup hbdd_above hy
  have hb_notin : b ∉ C := by
    intro hbC
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hCopen b hbC
    have hmem : b - ε/2 ∈ C := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    linarith [hb_le _ hmem]
  have hd_notin : d ∉ C := by
    intro hdC
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hCopen d hdC
    have hmem : d + ε/2 ∈ C := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    linarith [hd_ge _ hmem]
  have hCeq : C = Ioo b d := by
    apply Subset.antisymm
    · intro y hy
      exact ⟨lt_of_le_of_ne (hb_le y hy) (fun h => hb_notin (h ▸ hy)),
        lt_of_le_of_ne (hd_ge y hy) (fun h => hd_notin (h ▸ hy))⟩
    · intro y hy
      obtain ⟨c1, hc1, hc1y⟩ := exists_lt_of_csInf_lt hne hy.1
      obtain ⟨c2, hc2, hc2y⟩ := exists_lt_of_lt_csSup hne hy.2
      exact hCord.out hc1 hc2 ⟨hc1y.le, hc2y.le⟩
  have hbd : b < d := by
    have : y0 ∈ Ioo b d := hCeq ▸ hy0C
    linarith [this.1, this.2]
  have hb1 : -1 ≤ b := le_csInf hne (fun y hy => (hCbd y hy).1.le)
  have hd1 : d ≤ 1 := csSup_le hne (fun y hy => (hCbd y hy).2.le)
  have hlt : ∀ y ∈ Ioo b d, ‖X y‖ < 1/4 := by
    intro y hy
    have : y ∈ C := by rw [hCeq]; exact hy
    exact (hCV this).2
  -- endpoint b: if b > -1 then ‖X b‖ ≥ 1/4
  have hbend : -1 < b → 1/4 ≤ ‖X b‖ := by
    intro hb1'
    by_contra hlt'
    push Not at hlt'
    have hbV : b ∈ V := ⟨⟨hb1', by linarith⟩, hlt'⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hVopen b hbV
    have hSV : Ioo (b - ε/2) d ⊆ V := by
      intro y hy
      by_cases hyb : y ≤ b
      · exact hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1])
      · have : y ∈ C := by rw [hCeq]; exact ⟨lt_of_not_ge hyb, hy.2⟩
        exact hCV this
    have hy0S : y0 ∈ Ioo (b - ε/2) d := by
      have : y0 ∈ Ioo b d := hCeq ▸ hy0C
      exact ⟨by linarith [this.1], this.2⟩
    have hSC := (isPreconnected_Ioo (a := b - ε/2) (b := d)).subset_connectedComponentIn hy0S hSV
    have hmid : b - ε/4 ∈ Ioo (b - ε/2) d := ⟨by linarith, by linarith⟩
    have hmidC : b - ε/4 ∈ Ioo b d := by rw [← hCeq]; exact hSC hmid
    linarith [hmidC.1]
  -- endpoint d: if d < 1 then ‖X d‖ ≥ 1/4
  have hdend : d < 1 → 1/4 ≤ ‖X d‖ := by
    intro hd1'
    by_contra hlt'
    push Not at hlt'
    have hdV : d ∈ V := ⟨⟨by linarith, hd1'⟩, hlt'⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hVopen d hdV
    have hSV : Ioo b (d + ε/2) ⊆ V := by
      intro y hy
      by_cases hyd : d ≤ y
      · exact hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.2])
      · have : y ∈ C := by rw [hCeq]; exact ⟨hy.1, lt_of_not_ge hyd⟩
        exact hCV this
    have hy0S : y0 ∈ Ioo b (d + ε/2) := by
      have : y0 ∈ Ioo b d := hCeq ▸ hy0C
      exact ⟨this.1, by linarith [this.2]⟩
    have hSC := (isPreconnected_Ioo (a := b) (b := d + ε/2)).subset_connectedComponentIn hy0S hSV
    have hmid : d + ε/4 ∈ Ioo b (d + ε/2) := ⟨by linarith, by linarith⟩
    have hmidC : d + ε/4 ∈ Ioo b d := by rw [← hCeq]; exact hSC hmid
    linarith [hmidC.2]
  by_cases hbgt : -1 < b
  · exact ⟨b, d, b, hb1, hbd, hd1, hCeq, Or.inl rfl, hbend hbgt, hlt⟩
  · have hbeq : b = -1 := by linarith
    by_cases hdlt : d < 1
    · exact ⟨b, d, d, hb1, hbd, hd1, hCeq, Or.inr rfl, hdend hdlt, hlt⟩
    · exfalso
      have hdeq : d = 1 := by linarith
      obtain ⟨y, hyI, hyn⟩ := hout
      have : y ∈ Ioo b d := by rw [hbeq, hdeq]; exact hyI
      linarith [hlt y this]

/-- Per component (L8): the weighted mass of `{‖X‖ ≤ ρ}` inside the component through `y0`
is at most `128 (ρ+δ)` times the weighted mass of that component. -/
theorem comp_leave_bound {X : ℝ → Pos} (hX : ContDiff ℝ 2 X) {δ ρ : ℝ} (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ)
    (hsm : ρ + δ ≤ 1/8)
    (hint : ∀ b d : ℝ, -1 ≤ b → b < d → d ≤ 1 → (∀ y ∈ Ioo b d, ‖X y‖ < 1/4) →
      ∫ y in Icc b d, (1-|y|) * ‖deriv (deriv X) y‖ ≤ δ)
    (hout : ∃ y ∈ Ioo (-1:ℝ) 1, 1/4 < ‖X y‖) {y0 : ℝ}
    (hy0 : y0 ∈ (Ioo (-1:ℝ) 1 ∩ {y | ‖X y‖ < 1/4})) :
    ∫⁻ y in Ioo (-1:ℝ) 1 ∩ {y | ‖X y‖ ≤ ρ} ∩ connectedComponentIn (Ioo (-1:ℝ) 1 ∩ {y | ‖X y‖ < 1/4}) y0,
        ENNReal.ofReal ((1-|y|)*(1+‖X y‖)^(-3:ℝ)) ≤
      ENNReal.ofReal (128*(ρ+δ)) *
        ∫⁻ y in connectedComponentIn (Ioo (-1:ℝ) 1 ∩ {y | ‖X y‖ < 1/4}) y0,
          ENNReal.ofReal ((1-|y|)*(1+‖X y‖)^(-3:ℝ)) := by
  obtain ⟨b, d, e, hb1, hbd, hd1, hCeq, he, he4, hlt⟩ :=
    component_structure hX.continuous hy0 hout
  rw [hCeq]
  have hgood := hint b d hb1 hbd hd1 hlt
  have hchord : ∀ t ∈ Icc b d,
      ‖X t - ((1 - (t-b)/(d-b)) • X b + ((t-b)/(d-b)) • X d)‖ ≤ δ := by
    intro t ht
    have h := affine_green_error X hX b d δ hb1 hbd hd1 hδ hgood t ht
    unfold chord at h
    exact h
  have hP : ∀ y ∈ Ioo (-1:ℝ) 1 ∩ {y | ‖X y‖ ≤ ρ} ∩ Ioo b d, y ∈ Icc b d ∧ ‖X y‖ ≤ ρ := by
    intro y hy
    exact ⟨Ioo_subset_Icc_self hy.2, hy.1.2⟩
  have hvol := chord_geom_volume hbd hchord hρ hsm he he4 _ hP
  obtain ⟨M, hM0, hM1, hMlow⟩ := comp_weight_lower hX.continuous.norm.measurable hb1 hbd hd1
    (fun y _ => norm_nonneg _) (fun y hy => (hlt y hy).le)
  have hup : ∫⁻ y in Ioo (-1:ℝ) 1 ∩ {y | ‖X y‖ ≤ ρ} ∩ Ioo b d,
      ENNReal.ofReal ((1-|y|)*(1+‖X y‖)^(-3:ℝ)) ≤
      ENNReal.ofReal (16*(ρ+δ)*(d-b)) * ENNReal.ofReal M := by
    calc ∫⁻ y in Ioo (-1:ℝ) 1 ∩ {y | ‖X y‖ ≤ ρ} ∩ Ioo b d,
          ENNReal.ofReal ((1-|y|)*(1+‖X y‖)^(-3:ℝ))
        ≤ ∫⁻ _ in Ioo (-1:ℝ) 1 ∩ {y | ‖X y‖ ≤ ρ} ∩ Ioo b d, ENNReal.ofReal M := by
          refine setLIntegral_mono measurable_const (fun y hy => ?_)
          apply ENNReal.ofReal_le_ofReal
          have hyI := hy.2
          have hy1 : |y| ≤ 1 := abs_le.2 ⟨by linarith [hyI.1, hy.1.1.1], by linarith [hyI.2, hy.1.1.2]⟩
          have hfac1 : (1+‖X y‖)^(-3:ℝ) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg (X y)]) (by norm_num)
          have hpos : 0 ≤ 1 - |y| := by linarith
          have h1 : (1-|y|)*(1+‖X y‖)^(-3:ℝ) ≤ 1 - |y| :=
            mul_le_of_le_one_right hpos hfac1
          exact h1.trans (hM1 y hyI)
      _ = ENNReal.ofReal M * volume (Ioo (-1:ℝ) 1 ∩ {y | ‖X y‖ ≤ ρ} ∩ Ioo b d) := by
          rw [setLIntegral_const, mul_comm]
      _ ≤ ENNReal.ofReal M * ENNReal.ofReal (16*(ρ+δ)*(d-b)) := mul_le_mul_of_nonneg_left hvol zero_le
      _ = ENNReal.ofReal (16*(ρ+δ)*(d-b)) * ENNReal.ofReal M := mul_comm _ _
  calc ∫⁻ y in Ioo (-1:ℝ) 1 ∩ {y | ‖X y‖ ≤ ρ} ∩ Ioo b d,
        ENNReal.ofReal ((1-|y|)*(1+‖X y‖)^(-3:ℝ))
      ≤ ENNReal.ofReal (16*(ρ+δ)*(d-b)) * ENNReal.ofReal M := hup
    _ = ENNReal.ofReal (128*(ρ+δ)) * ENNReal.ofReal ((d-b)*M/8) := by
        have hn1 : (0:ℝ) ≤ 16*(ρ+δ)*(d-b) := mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
        have hn2 : (0:ℝ) ≤ 128*(ρ+δ) := by linarith
        rw [← ENNReal.ofReal_mul hn1, ← ENNReal.ofReal_mul hn2]
        congr 1
        ring
    _ ≤ ENNReal.ofReal (128*(ρ+δ)) * ∫⁻ y in Ioo b d,
          ENNReal.ofReal ((1-|y|)*(1+‖X y‖)^(-3:ℝ)) :=
        mul_le_mul_of_nonneg_left hMlow zero_le

/-- L8 (weighted leaving labels): the weighted mass of `{‖X‖ ≤ ρ}` on `(-1,1)` is at most
`128 (ρ+δ)` times the total weighted mass on `(-1,1)`, for a curve `X` with `‖X‖ > 1/4`
somewhere in `(-1,1)`. -/
theorem leave_weight {X : ℝ → Pos} (hX : ContDiff ℝ 2 X) {δ ρ : ℝ} (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ)
    (hsm : ρ + δ ≤ 1/8)
    (hint : ∀ b d : ℝ, -1 ≤ b → b < d → d ≤ 1 → (∀ y ∈ Ioo b d, ‖X y‖ < 1/4) →
      ∫ y in Icc b d, (1-|y|) * ‖deriv (deriv X) y‖ ≤ δ)
    (hout : ∃ y ∈ Ioo (-1:ℝ) 1, 1/4 < ‖X y‖) :
    ∫⁻ y in Ioo (-1:ℝ) 1 ∩ {y | ‖X y‖ ≤ ρ}, ENNReal.ofReal ((1-|y|)*(1+‖X y‖)^(-3:ℝ)) ≤
      ENNReal.ofReal (128*(ρ+δ)) * ∫⁻ y in Ioo (-1:ℝ) 1,
        ENNReal.ofReal ((1-|y|)*(1+‖X y‖)^(-3:ℝ)) := by
  set V := Ioo (-1:ℝ) 1 ∩ {y | ‖X y‖ < 1/4} with hVdef
  have hVopen : IsOpen V :=
    isOpen_Ioo.inter (isOpen_lt (continuous_norm.comp hX.continuous) continuous_const)
  let ι := {C : Set ℝ // ∃ y ∈ V, C = connectedComponentIn V y}
  have hpd : Pairwise (fun i j : ι => Disjoint i.1 j.1) := by
    intro i j hij
    show Disjoint i.1 j.1
    obtain ⟨y1, hy1, hi⟩ := i.2
    obtain ⟨y2, hy2, hj⟩ := j.2
    rw [Set.disjoint_left]
    intro z hz1 hz2
    apply hij
    apply Subtype.ext
    have h1 : connectedComponentIn V y1 = connectedComponentIn V z :=
      connectedComponentIn_eq (hi ▸ hz1)
    have h2 : connectedComponentIn V y2 = connectedComponentIn V z :=
      connectedComponentIn_eq (hj ▸ hz2)
    rw [hi, hj, h1, h2]
  have hcount : Countable ι := by
    refine Pairwise.countable_of_isOpen_disjoint hpd (fun i => ?_) (fun i => ?_)
    · obtain ⟨y, hy, hi⟩ := i.2
      show IsOpen i.1
      rw [hi]; exact hVopen.connectedComponentIn
    · obtain ⟨y, hy, hi⟩ := i.2
      show i.1.Nonempty
      rw [hi]; exact ⟨y, mem_connectedComponentIn hy⟩
  haveI := hcount
  have hmeas : ∀ i : ι, MeasurableSet i.1 := by
    intro i
    obtain ⟨y, hy, hi⟩ := i.2
    show MeasurableSet i.1
    rw [hi]; exact (hVopen.connectedComponentIn).measurableSet
  have hPsub : Ioo (-1:ℝ) 1 ∩ {y | ‖X y‖ ≤ ρ} ⊆
      ⋃ i : ι, (Ioo (-1:ℝ) 1 ∩ {y | ‖X y‖ ≤ ρ}) ∩ i.1 := by
    intro y hy
    have hρ4 : ρ < 1/4 := by linarith
    have hyV : y ∈ V := ⟨hy.1, lt_of_le_of_lt (show ‖X y‖ ≤ ρ from hy.2) hρ4⟩
    refine mem_iUnion.2 ⟨⟨connectedComponentIn V y, y, hyV, rfl⟩, hy, ?_⟩
    exact mem_connectedComponentIn hyV
  calc ∫⁻ y in Ioo (-1:ℝ) 1 ∩ {y | ‖X y‖ ≤ ρ}, ENNReal.ofReal ((1-|y|)*(1+‖X y‖)^(-3:ℝ))
      ≤ ∫⁻ y in ⋃ i : ι, (Ioo (-1:ℝ) 1 ∩ {y | ‖X y‖ ≤ ρ}) ∩ i.1,
          ENNReal.ofReal ((1-|y|)*(1+‖X y‖)^(-3:ℝ)) := lintegral_mono_set hPsub
    _ ≤ ∑' i : ι, ∫⁻ y in (Ioo (-1:ℝ) 1 ∩ {y | ‖X y‖ ≤ ρ}) ∩ i.1,
          ENNReal.ofReal ((1-|y|)*(1+‖X y‖)^(-3:ℝ)) := lintegral_iUnion_le _ _
    _ ≤ ∑' i : ι, ENNReal.ofReal (128*(ρ+δ)) * ∫⁻ y in i.1,
          ENNReal.ofReal ((1-|y|)*(1+‖X y‖)^(-3:ℝ)) := by
        refine ENNReal.tsum_le_tsum (fun i => ?_)
        obtain ⟨y0, hy0, hi⟩ := i.2
        have key := comp_leave_bound hX hρ hδ hsm hint hout hy0
        rw [← hi] at key
        exact key
    _ = ENNReal.ofReal (128*(ρ+δ)) * ∑' i : ι, ∫⁻ y in i.1,
          ENNReal.ofReal ((1-|y|)*(1+‖X y‖)^(-3:ℝ)) := ENNReal.tsum_mul_left
    _ = ENNReal.ofReal (128*(ρ+δ)) * ∫⁻ y in ⋃ i : ι, i.1,
          ENNReal.ofReal ((1-|y|)*(1+‖X y‖)^(-3:ℝ)) := by
        rw [lintegral_iUnion hmeas hpd]
    _ ≤ ENNReal.ofReal (128*(ρ+δ)) * ∫⁻ y in Ioo (-1:ℝ) 1,
          ENNReal.ofReal ((1-|y|)*(1+‖X y‖)^(-3:ℝ)) := by
        refine mul_le_mul_of_nonneg_left (lintegral_mono_set ?_) zero_le
        intro y hy
        obtain ⟨i, hi⟩ := mem_iUnion.1 hy
        obtain ⟨y0, hy0, hi0⟩ := i.2
        have : i.1 ⊆ V := by rw [hi0]; exact connectedComponentIn_subset _ _
        exact (this hi).1

end RepulsiveChaos
