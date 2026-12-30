module

public import RieszChaos.ProofsB.SoftReverse.Sde7M2
public import RieszChaos.ProofsB.SoftReverse.SdtRowMain

/-! # M3: second moments of the force kernel (prefix `sde7_`)

`|K^d|² ≤ C² E_4`, `∫ E_4(x_z - x_·) dμ ≤ C'/d` (dyadic row bound at exponent `4`, as `sdt_row`),
hence `∫ ‖L z w‖² dν(w) ≤ C5/d` and `∫ ‖L z w‖² dν(z) ≤ C5/d`. -/

@[expose] public section

open MeasureTheory Set Filter Topology Finset
open scoped InnerProductSpace RealInnerProductSpace ENNReal

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB.SoftUniform

/-- `E_2² = E_4`. -/
lemma sde7_sdyE_sq {d : ℝ} (hd : 0 < d) (x : Pos) : (sdyE 2 d x) ^ 2 = sdyE 4 d x := by
  unfold sdyE
  have hm : 0 ≤ max ‖x‖ d := hd.le.trans (le_max_right _ _)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hm]
  norm_num

/-- `E_4 ≤ d⁻⁴`. -/
lemma sde7_sdyE_le {d : ℝ} (hd : 0 < d) (x : Pos) : sdyE 4 d x ≤ d ^ (-4 : ℝ) := by
  unfold sdyE
  exact Real.rpow_le_rpow_of_nonpos hd (le_max_right _ _) (by norm_num)

/-- Pointwise second moment of the force kernel. -/
lemma sde7_L_sq_le {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T) (z w : Phase) :
    ‖regularisedForceKernel 2 χ d g s z w‖ ^ 2
      ≤ 2 * C ^ 2 * sdyE 4 d (position z - position w) + 2 * C ^ 2 := by
  have hd := hD.d_pos
  have hK : ‖regularisedKernel 2 χ d (position z - position w)‖
      ≤ C * sdyE 2 d (position z - position w) := hD.ker _
  have hE : ‖regularisedRieszField 2 χ d g s (position z)‖ ≤ C := hD.field s hs _
  unfold regularisedForceKernel
  have h1 : ‖regularisedKernel 2 χ d (position z - position w)
      - regularisedRieszField 2 χ d g s (position z)‖ ^ 2
      ≤ 2 * ‖regularisedKernel 2 χ d (position z - position w)‖ ^ 2
        + 2 * ‖regularisedRieszField 2 χ d g s (position z)‖ ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le
      (regularisedKernel 2 χ d (position z - position w))
      (regularisedRieszField 2 χ d g s (position z))) 2
    nlinarith [sq_nonneg (‖regularisedKernel 2 χ d (position z - position w)‖
      - ‖regularisedRieszField 2 χ d g s (position z)‖)]
  have h2 : ‖regularisedKernel 2 χ d (position z - position w)‖ ^ 2
      ≤ C ^ 2 * sdyE 4 d (position z - position w) := by
    have := pow_le_pow_left₀ (norm_nonneg _) hK 2
    rw [mul_pow, sde7_sdyE_sq hd] at this
    exact this
  have h3 : ‖regularisedRieszField 2 χ d g s (position z)‖ ^ 2 ≤ C ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hE 2
  nlinarith [h1, h2, h3]

/-- Geometric sum of the scale weights `(2^k d)^{-1}`. -/
lemma sde7_geom_inv {d : ℝ} (hd : 0 < d) (K : ℕ) :
    ∑ k ∈ Finset.range K, ((2:ℝ) ^ k * d) ^ ((3:ℝ) - 4) ≤ 2 / d := by
  have he : ∀ k : ℕ, ((2:ℝ) ^ k * d) ^ ((3:ℝ) - 4) = (1 / d) * (1 / 2) ^ k := by
    intro k
    rw [show (3:ℝ) - 4 = -1 by norm_num, Real.rpow_neg_one, one_div_pow]
    field_simp
  simp_rw [he]
  rw [← Finset.mul_sum]
  have hg := sum_geometric_two_le K
  calc (1 / d) * ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k ≤ (1 / d) * 2 :=
        mul_le_mul_of_nonneg_left hg (by positivity)
    _ = 2 / d := by ring

/-- The dyadic row bound at exponent `4`: `∫ E_4(X_s(z,z')) dμ(z') ≤ C'/d`. -/
theorem sde7_row4 (C : ℝ) : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase), SdyData C d T χ g Φ →
    ∀ s ∈ softTimeInterval T, ∀ z : Phase,
      ∫ z', sdyE 4 d (sdyX Φ s z z') ∂(vlasovMeasure g 0) ≤ C' / d := by
  refine ⟨1 + 16 * (sdtQ C).toReal, add_nonneg zero_le_one
    (mul_nonneg (by norm_num) ENNReal.toReal_nonneg), ?_⟩
  intro d T χ g Φ hD s hs z
  have h0 : (0:ℝ) ∈ softTimeInterval T := ⟨le_rfl, by linarith [hs.1, hs.2]⟩
  have : IsProbabilityMeasure (vlasovMeasure g 0) := hD.prob 0 h0
  obtain ⟨K, hK1, _, _⟩ := sdt_scale_exists hD.d_pos hD.d_le
  have hcore : ∫ z', sdyE 4 d (sdyX Φ s z z') ∂(vlasovMeasure g 0) ≤
      1 + ∑ k ∈ Finset.range K, 8 * (sdtQ C).toReal * ((2:ℝ) ^ k * d) ^ ((3:ℝ) - 4) :=
    sdt_row_core (vlasovMeasure g 0) (fun z' => sdyX Φ s z z')
      (sdt_sdyX_continuous_right hD.frame hs z).measurable (by norm_num : (0:ℝ) < 4)
      ENNReal.toReal_nonneg (fun a ha => sdt_one_time_bound hD hs z ha) hD.d_pos K hK1
  have hsum := sde7_geom_inv hD.d_pos K
  have h8 : ∑ k ∈ Finset.range K, 8 * (sdtQ C).toReal * ((2:ℝ) ^ k * d) ^ ((3:ℝ) - 4)
      ≤ 8 * (sdtQ C).toReal * (2 / d) := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hsum (by positivity)
  have hfin : 1 + 8 * (sdtQ C).toReal * (2 / d) ≤ (1 + 16 * (sdtQ C).toReal) / d := by
    have hd0 : d ≠ 0 := hD.d_pos.ne'
    have e1 : 1 + 8 * (sdtQ C).toReal * (2 / d) = (d + 16 * (sdtQ C).toReal) / d := by
      field_simp
      ring
    rw [e1]
    apply div_le_div_of_nonneg_right _ hD.d_pos.le
    linarith [hD.d_le]
  exact hcore.trans ((add_le_add (le_refl (1:ℝ)) h8).trans hfin)

/-- The row bound integrating over the first mark `z` with `z'` fixed, for `E_4`. -/
lemma sde7_row4_left {C : ℝ} (C4 : ℝ)
    (hrow : ∀ (d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase),
      SdyData C d T χ g Φ → ∀ s ∈ softTimeInterval T, ∀ z : Phase,
        ∫ z', sdyE 4 d (sdyX Φ s z z') ∂(vlasovMeasure g 0) ≤ C4 / d)
    (d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase)
    (hD : SdyData C d T χ g Φ) (s : ℝ) (hs : s ∈ softTimeInterval T) (z' : Phase) :
    ∫ z, sdyE 4 d (sdyX Φ s z z') ∂(vlasovMeasure g 0) ≤ C4 / d := by
  have hfun : (fun z => sdyE 4 d (sdyX Φ s z z')) = (fun z => sdyE 4 d (sdyX Φ s z' z)) :=
    funext fun z => sdt_sdyE_swap 4 d Φ s z z'
  rw [hfun]
  exact hrow d T χ g Φ hD s hs z'

/-- Second moment in the second mark: `∫ ‖L z w‖² dν(w) ≤ 2C²(C4/d) + 2C²`. -/
lemma sde7_L_row_sq {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T) {C4 : ℝ}
    (hrow : ∀ ζ0 : Phase, ∫ ζ, sdyE 4 d (sdyX Φ s ζ0 ζ) ∂(vlasovMeasure g 0) ≤ C4 / d)
    (z : Phase) :
    ∫ w : Phase, ‖regularisedForceKernel 2 χ d g s z w‖ ^ 2 ∂(vlasovMeasure g s)
      ≤ 2 * C ^ 2 * (C4 / d) + 2 * C ^ 2 := by
  have h0 : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, by linarith [hs.1, hs.2]⟩
  have : IsProbabilityMeasure (vlasovMeasure g 0) := hD.prob 0 h0
  have : IsProbabilityMeasure (vlasovMeasure g s) := hD.prob s hs
  have hd := hD.d_pos
  set ζ0 := Φ 0 s z with hζ0
  have hz : Φ s 0 ζ0 = z := sde5_forth_back hD hs z
  have hLm : Measurable (fun p : Phase × Phase => regularisedForceKernel 2 χ d g s p.1 p.2) :=
    sde5_L_measurable hD hs
  have hF : Measurable (fun w : Phase => ‖regularisedForceKernel 2 χ d g s z w‖ ^ 2) :=
    ((hLm.comp (measurable_const.prodMk measurable_id)).norm).pow_const 2
  rw [sde5_push_integral hD hs _ hF]
  have hmeasX : Measurable (fun ζ : Phase => sdyE 4 d (sdyX Φ s ζ0 ζ)) :=
    (sdt_sdyE_measurable 4 d).comp (sdt_sdyX_continuous_right hD.frame hs ζ0).measurable
  have hE4 : Integrable (fun ζ : Phase => sdyE 4 d (sdyX Φ s ζ0 ζ)) (vlasovMeasure g 0) :=
    Integrable.mono' (integrable_const (d ^ (-4 : ℝ))) hmeasX.aestronglyMeasurable
      (ae_of_all _ fun ζ => by
        rw [Real.norm_of_nonneg (sdt_sdyE_nonneg 4 d hd _)]
        exact sde7_sdyE_le hd _)
  calc ∫ ζ : Phase, ‖regularisedForceKernel 2 χ d g s z (Φ s 0 ζ)‖ ^ 2 ∂(vlasovMeasure g 0)
      ≤ ∫ ζ : Phase, (2 * C ^ 2 * sdyE 4 d (sdyX Φ s ζ0 ζ) + 2 * C ^ 2) ∂(vlasovMeasure g 0) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun ζ => by positivity)
          ((hE4.const_mul _).add (integrable_const _)) (ae_of_all _ fun ζ => ?_)
        dsimp only
        have h := sde7_L_sq_le hD hs z (Φ s 0 ζ)
        have e : sdyX Φ s ζ0 ζ = position z - position (Φ s 0 ζ) := by
          unfold sdyX
          rw [hz]
        rw [e]
        exact h
    _ = 2 * C ^ 2 * ∫ ζ : Phase, sdyE 4 d (sdyX Φ s ζ0 ζ) ∂(vlasovMeasure g 0) + 2 * C ^ 2 := by
        rw [integral_add (hE4.const_mul _) (integrable_const _), integral_const_mul]
        simp
    _ ≤ 2 * C ^ 2 * (C4 / d) + 2 * C ^ 2 := by
        have := mul_le_mul_of_nonneg_left (hrow ζ0) (by positivity : (0:ℝ) ≤ 2 * C ^ 2)
        linarith

/-- Second moment in the first mark: `∫ ‖L z w‖² dν(z) ≤ 2C²(C4/d) + 2C²`. -/
lemma sde7_L_col_sq {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {s : ℝ} (hs : s ∈ softTimeInterval T) {C4 : ℝ}
    (hcol : ∀ ζ0 : Phase, ∫ ζ, sdyE 4 d (sdyX Φ s ζ ζ0) ∂(vlasovMeasure g 0) ≤ C4 / d)
    (w : Phase) :
    ∫ z : Phase, ‖regularisedForceKernel 2 χ d g s z w‖ ^ 2 ∂(vlasovMeasure g s)
      ≤ 2 * C ^ 2 * (C4 / d) + 2 * C ^ 2 := by
  have h0 : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, by linarith [hs.1, hs.2]⟩
  have : IsProbabilityMeasure (vlasovMeasure g 0) := hD.prob 0 h0
  have : IsProbabilityMeasure (vlasovMeasure g s) := hD.prob s hs
  have hd := hD.d_pos
  set ζ0 := Φ 0 s w with hζ0
  have hw : Φ s 0 ζ0 = w := sde5_forth_back hD hs w
  have hLm : Measurable (fun p : Phase × Phase => regularisedForceKernel 2 χ d g s p.1 p.2) :=
    sde5_L_measurable hD hs
  have hF : Measurable (fun z : Phase => ‖regularisedForceKernel 2 χ d g s z w‖ ^ 2) :=
    ((hLm.comp (measurable_id.prodMk measurable_const)).norm).pow_const 2
  rw [sde5_push_integral hD hs _ hF]
  have hfun : (fun ζ : Phase => sdyE 4 d (sdyX Φ s ζ ζ0))
      = fun ζ : Phase => sdyE 4 d (sdyX Φ s ζ0 ζ) :=
    funext fun ζ => sdt_sdyE_swap 4 d Φ s ζ ζ0
  have hmeasX : Measurable (fun ζ : Phase => sdyE 4 d (sdyX Φ s ζ ζ0)) := by
    rw [hfun]
    exact (sdt_sdyE_measurable 4 d).comp (sdt_sdyX_continuous_right hD.frame hs ζ0).measurable
  have hE4 : Integrable (fun ζ : Phase => sdyE 4 d (sdyX Φ s ζ ζ0)) (vlasovMeasure g 0) :=
    Integrable.mono' (integrable_const (d ^ (-4 : ℝ))) hmeasX.aestronglyMeasurable
      (ae_of_all _ fun ζ => by
        rw [Real.norm_of_nonneg (sdt_sdyE_nonneg 4 d hd _)]
        exact sde7_sdyE_le hd _)
  calc ∫ ζ : Phase, ‖regularisedForceKernel 2 χ d g s (Φ s 0 ζ) w‖ ^ 2 ∂(vlasovMeasure g 0)
      ≤ ∫ ζ : Phase, (2 * C ^ 2 * sdyE 4 d (sdyX Φ s ζ ζ0) + 2 * C ^ 2) ∂(vlasovMeasure g 0) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun ζ => by positivity)
          ((hE4.const_mul _).add (integrable_const _)) (ae_of_all _ fun ζ => ?_)
        dsimp only
        have h := sde7_L_sq_le hD hs (Φ s 0 ζ) w
        have e : sdyX Φ s ζ ζ0 = position (Φ s 0 ζ) - position w := by
          unfold sdyX
          rw [hw]
        rw [e]
        exact h
    _ = 2 * C ^ 2 * ∫ ζ : Phase, sdyE 4 d (sdyX Φ s ζ ζ0) ∂(vlasovMeasure g 0) + 2 * C ^ 2 := by
        rw [integral_add (hE4.const_mul _) (integrable_const _), integral_const_mul]
        simp
    _ ≤ 2 * C ^ 2 * (C4 / d) + 2 * C ^ 2 := by
        have := mul_le_mul_of_nonneg_left (hcol ζ0) (by positivity : (0:ℝ) ≤ 2 * C ^ 2)
        linarith

/-- Absorbing the constant term into the `1/d` factor (uses `d ≤ 1`). -/
lemma sde7_div_aux {A B d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hB : 0 ≤ B) :
    A / d + B ≤ (A + B) / d := by
  rw [add_div]
  have : B ≤ B / d := by
    rw [le_div_iff₀ hd]
    nlinarith
  linarith

/-- M3: uniform second moments and sup bound of the force kernel. -/
theorem sde7_M3 (C : ℝ) : ∃ C5 : ℝ, 0 ≤ C5 ∧ ∀ (d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase), SdyData C d T χ g Φ →
    ∀ s ∈ softTimeInterval T,
      (∀ z : Phase, ∫ w : Phase, ‖regularisedForceKernel 2 χ d g s z w‖ ^ 2
          ∂(vlasovMeasure g s) ≤ C5 / d) ∧
      (∀ w : Phase, ∫ z : Phase, ‖regularisedForceKernel 2 χ d g s z w‖ ^ 2
          ∂(vlasovMeasure g s) ≤ C5 / d) ∧
      (∀ z w : Phase, ‖regularisedForceKernel 2 χ d g s z w‖ ≤ C5 / d ^ 2) := by
  obtain ⟨C4, hC4, hrow⟩ := sde7_row4 C
  refine ⟨2 * C ^ 2 * C4 + 2 * C ^ 2 + 2 * |C|, by positivity, ?_⟩
  intro d T χ g Φ hD s hs
  have hd := hD.d_pos
  have hd1 := hD.d_le
  have hC0 : 0 ≤ C := le_trans zero_le_one hD.C_one
  have hrowz : ∀ ζ0 : Phase, ∫ ζ, sdyE 4 d (sdyX Φ s ζ0 ζ) ∂(vlasovMeasure g 0) ≤ C4 / d :=
    fun ζ0 => hrow d T χ g Φ hD s hs ζ0
  have hcolz : ∀ ζ0 : Phase, ∫ ζ, sdyE 4 d (sdyX Φ s ζ ζ0) ∂(vlasovMeasure g 0) ≤ C4 / d :=
    fun ζ0 => sde7_row4_left C4 hrow d T χ g Φ hD s hs ζ0
  have hA : 2 * C ^ 2 * C4 + 2 * C ^ 2 ≤ 2 * C ^ 2 * C4 + 2 * C ^ 2 + 2 * |C| := by
    linarith [abs_nonneg C]
  have hB2 : (0:ℝ) ≤ 2 * C ^ 2 := by positivity
  refine ⟨fun z => ?_, fun w => ?_, fun z w => ?_⟩
  · refine (sde7_L_row_sq hD hs hrowz z).trans ?_
    have e : 2 * C ^ 2 * (C4 / d) = (2 * C ^ 2 * C4) / d := by ring
    rw [e]
    have := sde7_div_aux (A := 2 * C ^ 2 * C4) (B := 2 * C ^ 2) hd hd1 hB2
    exact this.trans (div_le_div_of_nonneg_right hA hd.le)
  · refine (sde7_L_col_sq hD hs hcolz w).trans ?_
    have e : 2 * C ^ 2 * (C4 / d) = (2 * C ^ 2 * C4) / d := by ring
    rw [e]
    have := sde7_div_aux (A := 2 * C ^ 2 * C4) (B := 2 * C ^ 2) hd hd1 hB2
    exact this.trans (div_le_div_of_nonneg_right hA hd.le)
  · have hL := sde5_L_bound hD hs z w
    have hd2 : d ^ 2 ≤ 1 := by nlinarith
    have hd2p : 0 < d ^ 2 := by positivity
    have h1 : C * (1 / d ^ 2) ≤ |C| / d ^ 2 := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (le_abs_self C) hd2p.le
    have h2 : C ≤ |C| / d ^ 2 := by
      rw [le_div_iff₀ hd2p]
      nlinarith [mul_le_mul_of_nonneg_left hd2 hC0, le_abs_self C]
    have h3 : |C| / d ^ 2 + |C| / d ^ 2 ≤ (2 * C ^ 2 * C4 + 2 * C ^ 2 + 2 * |C|) / d ^ 2 := by
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ hd2p.le
      nlinarith [sq_nonneg C, hC4, abs_nonneg C]
    linarith [hL, h1, h2, h3]

end RieszChaos.ProofsB
