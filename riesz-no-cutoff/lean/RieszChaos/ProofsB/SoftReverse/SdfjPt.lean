module

public import RieszChaos.ProofsB.SoftReverse.SdfjX
public import RieszChaos.ProofsB.SoftReverse.SdkBound

/-! # Pointwise bounds for `F_t`, `F_t - G_t` (prefix `sdfj_`)

For a fixed mark pair `p`, `F_t p = ∫_0^t (W r p.1 p.2 + W r p.2 p.1)`, `G_t` the same with `W0`:
* `|F_t p| ≤ c (A_t p + t)`, with `c = 2 C_W` (`sdk_W_bound`);
* `|F_t p - G_t p| ≤ 2 C₁ (B_t p + √d (A_t p + t))` from the hypothesis `hR`. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open RieszChaos RieszChaos.ProofsB.SoftUniform

namespace RieszChaos.ProofsB

lemma sdfj_abs_int_le {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b)
    (h : ∀ r ∈ Icc a b, |f r| ≤ g r) : |∫ r in a..b, f r| ≤ ∫ r in a..b, g r :=
  (intervalIntegral.abs_integral_le_integral_abs hab).trans
    (intervalIntegral.integral_mono_on hab hf.abs hg (fun r hr => h r hr))

/-- Interval integrability of a time-continuous kernel along `[0,t]`. -/
lemma sdfj_Wcont_r {T t : ℝ} (W : ℝ → Phase → Phase → ℝ)
    (hW : ContinuousOn (fun P : ℝ × (Phase × Phase) => W P.1 P.2.1 P.2.2)
      (softTimeInterval T ×ˢ (univ : Set (Phase × Phase))))
    (ht : 0 ≤ t) (htT : t ≤ T) (z z' : Phase) :
    IntervalIntegrable (fun r => W r z z') volume 0 t := by
  have hc : ContinuousOn (fun r => W r z z') (Icc 0 t) := by
    refine hW.comp (continuous_id.prodMk (continuous_const :
      Continuous fun _ : ℝ => (z, z'))).continuousOn ?_
    intro r hr
    exact ⟨⟨hr.1, hr.2.trans htT⟩, Set.mem_univ _⟩
  exact hc.intervalIntegrable_of_Icc ht

/-- Bound `|F_t p| ≤ 2 C_W (A_t p + t)`. -/
lemma sdfj_F_bound (C : ℝ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ (d T : ℝ) (χ : ℝ → ℝ)
    (g : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase), SdyData C d T χ g Φ →
    ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ p : Phase × Phase,
      |sdfj_F (sdyW χ d g Φ) t p| ≤ c * (sdfj_A d Φ t p + t) := by
  obtain ⟨CW, hCW0, hW⟩ := sdk_W_bound C
  refine ⟨2 * CW, by linarith, ?_⟩
  intro d T χ g Φ hD t ht htT p
  have hd := hD.d_pos
  have hi1 := sdfj_Wcont_r _ (sdk_W_jointCont hD) ht htT p.1 p.2
  have hi2 := sdfj_Wcont_r _ (sdk_W_jointCont hD) ht htT p.2 p.1
  have hE := sdfcov_E_ii hD.frame 2 hd p ht htT
  have hi3 : IntervalIntegrable (fun r => 2 * CW * (sdyE 2 d (sdyX Φ r p.1 p.2) + 1)) volume 0 t :=
    (hE.add intervalIntegrable_const).const_mul _
  have hint12 := hi1.add hi2
  unfold sdfj_F sdfj_A
  calc |∫ r in (0:ℝ)..t, (sdyW χ d g Φ r p.1 p.2 + sdyW χ d g Φ r p.2 p.1)|
      ≤ ∫ r in (0:ℝ)..t, 2 * CW * (sdyE 2 d (sdyX Φ r p.1 p.2) + 1) := by
        refine sdfj_abs_int_le ht hint12 hi3 (fun r hr => ?_)
        have hrS : r ∈ softTimeInterval T := ⟨hr.1, hr.2.trans htT⟩
        have hW1 := (hW d T χ g Φ hD r hrS p.1 p.2).1
        have hW2 := (hW d T χ g Φ hD r hrS p.2 p.1).1
        have hsw := sdfcov_sdyE_swap 2 d Φ r p.1 p.2
        rw [hsw] at hW2
        calc |sdyW χ d g Φ r p.1 p.2 + sdyW χ d g Φ r p.2 p.1|
            ≤ |sdyW χ d g Φ r p.1 p.2| + |sdyW χ d g Φ r p.2 p.1| := abs_add_le _ _
          _ ≤ CW * (sdyE 2 d (sdyX Φ r p.1 p.2) + 1) + CW * (sdyE 2 d (sdyX Φ r p.1 p.2) + 1) :=
              add_le_add hW1 hW2
          _ = 2 * CW * (sdyE 2 d (sdyX Φ r p.1 p.2) + 1) := by ring
    _ = 2 * CW * ((∫ r in (0:ℝ)..t, sdyE 2 d (sdyX Φ r p.1 p.2)) + t) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hE
          intervalIntegrable_const]
        simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]

/-- The kernel `W0` is interval integrable along `[0,t]` (measurable and bounded there). -/
lemma sdfj_W0_ii {C C₁ : ℝ} {d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) (W0 : ℝ → Phase → Phase → ℝ)
    (hW0m : Measurable (fun q : ℝ × (Phase × Phase) => W0 q.1 q.2.1 q.2.2))
    (hR : ∀ s ∈ softTimeInterval T, ∀ z z' : Phase,
      |sdyW χ d g Φ s z z' - W0 s z z'| ≤
        C₁ * (d * sdyE 3 d (sdyX Φ s z z') + Real.sqrt d * sdyE 2 d (sdyX Φ s z z') + Real.sqrt d))
    {t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) (z z' : Phase) :
    IntervalIntegrable (fun r => W0 r z z') volume 0 t := by
  obtain ⟨CW, hCW0, hW⟩ := sdk_W_bound C
  have hd := hD.d_pos
  have hsq : 0 ≤ Real.sqrt d := Real.sqrt_nonneg d
  have hm : Measurable (fun r => W0 r z z') :=
    hW0m.comp (measurable_id.prodMk (measurable_const (a := (z, z'))))
  have hB : ∀ r ∈ Icc (0:ℝ) t, |W0 r z z'| ≤
      CW / d ^ 2 + |C₁| * (d * d ^ (-(3:ℝ)) + Real.sqrt d * d ^ (-(2:ℝ)) + Real.sqrt d) := by
    intro r hr
    have hrS : r ∈ softTimeInterval T := ⟨hr.1, hr.2.trans htT⟩
    have hWb := (hW d T χ g Φ hD r hrS z z').2
    have hR' := hR r hrS z z'
    have hE3 : sdyE 3 d (sdyX Φ r z z') ≤ d ^ (-(3:ℝ)) :=
      le_trans (le_abs_self _) (sdfj_E_bound (by norm_num) hd _)
    have hE2 : sdyE 2 d (sdyX Φ r z z') ≤ d ^ (-(2:ℝ)) :=
      le_trans (le_abs_self _) (sdfj_E_bound (by norm_num) hd _)
    have hE3' : 0 ≤ sdyE 3 d (sdyX Φ r z z') := by
      unfold sdyE; exact Real.rpow_nonneg (le_trans hd.le (le_max_right _ _)) _
    have hE2' : 0 ≤ sdyE 2 d (sdyX Φ r z z') := sdk_E_nonneg hd _
    have hsum : d * sdyE 3 d (sdyX Φ r z z') + Real.sqrt d * sdyE 2 d (sdyX Φ r z z') + Real.sqrt d
        ≤ d * d ^ (-(3:ℝ)) + Real.sqrt d * d ^ (-(2:ℝ)) + Real.sqrt d := by
      have h1 := mul_le_mul_of_nonneg_left hE3 hd.le
      have h2 := mul_le_mul_of_nonneg_left hE2 hsq
      linarith
    have hsum0 : 0 ≤ d * sdyE 3 d (sdyX Φ r z z') + Real.sqrt d * sdyE 2 d (sdyX Φ r z z')
        + Real.sqrt d := by
      have h1 := mul_nonneg hd.le hE3'
      have h2 := mul_nonneg hsq hE2'
      linarith
    have hC1 : C₁ * (d * sdyE 3 d (sdyX Φ r z z') + Real.sqrt d * sdyE 2 d (sdyX Φ r z z')
        + Real.sqrt d) ≤ |C₁| * (d * d ^ (-(3:ℝ)) + Real.sqrt d * d ^ (-(2:ℝ)) + Real.sqrt d) := by
      have := mul_le_mul (le_abs_self C₁) hsum hsum0 (abs_nonneg _)
      linarith
    have hWW : |W0 r z z'| ≤ |sdyW χ d g Φ r z z'| + |sdyW χ d g Φ r z z' - W0 r z z'| := by
      have := abs_sub (sdyW χ d g Φ r z z') (sdyW χ d g Φ r z z' - W0 r z z')
      rw [show sdyW χ d g Φ r z z' - (sdyW χ d g Φ r z z' - W0 r z z') = W0 r z z' by ring] at this
      exact this
    linarith [hWW, hR', hC1, hWb]
  exact sdfcov_ii_bdd hm ht hB

/-- `|F_t p - G_t p| ≤ 2 C₁ (B_t p + √d (A_t p + t))` from the hypothesis `hR`. -/
lemma sdfj_FG_bound {C C₁ d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) (W0 : ℝ → Phase → Phase → ℝ)
    (hW0m : Measurable (fun q : ℝ × (Phase × Phase) => W0 q.1 q.2.1 q.2.2))
    (hR : ∀ s ∈ softTimeInterval T, ∀ z z' : Phase,
      |sdyW χ d g Φ s z z' - W0 s z z'| ≤
        C₁ * (d * sdyE 3 d (sdyX Φ s z z') + Real.sqrt d * sdyE 2 d (sdyX Φ s z z') + Real.sqrt d))
    (hC₁ : 0 ≤ C₁) {t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) (p : Phase × Phase) :
    |sdfj_F (sdyW χ d g Φ) t p - sdfj_F W0 t p|
      ≤ 2 * C₁ * (sdfj_B d Φ t p + Real.sqrt d * (sdfj_A d Φ t p + t)) := by
  have hd := hD.d_pos
  have hsq := Real.sqrt_nonneg d
  have hWi1 := sdfj_Wcont_r _ (sdk_W_jointCont hD) ht htT p.1 p.2
  have hWi2 := sdfj_Wcont_r _ (sdk_W_jointCont hD) ht htT p.2 p.1
  have hW0i1 := sdfj_W0_ii hD W0 hW0m hR ht htT p.1 p.2
  have hW0i2 := sdfj_W0_ii hD W0 hW0m hR ht htT p.2 p.1
  have hE3 := sdfcov_E_ii hD.frame 3 hd p ht htT
  have hE2 := sdfcov_E_ii hD.frame 2 hd p ht htT
  have hh : IntervalIntegrable (fun r => d * sdyE 3 d (sdyX Φ r p.1 p.2)
      + Real.sqrt d * sdyE 2 d (sdyX Φ r p.1 p.2) + Real.sqrt d) volume 0 t :=
    ((hE3.const_mul d).add (hE2.const_mul _)).add intervalIntegrable_const
  have hg : IntervalIntegrable (fun r => 2 * C₁ * (d * sdyE 3 d (sdyX Φ r p.1 p.2)
      + Real.sqrt d * sdyE 2 d (sdyX Φ r p.1 p.2) + Real.sqrt d)) volume 0 t :=
    hh.const_mul _
  have hsplit : ∫ r in (0:ℝ)..t, (d * sdyE 3 d (sdyX Φ r p.1 p.2)
      + Real.sqrt d * sdyE 2 d (sdyX Φ r p.1 p.2) + Real.sqrt d)
      = (∫ r in (0:ℝ)..t, d * sdyE 3 d (sdyX Φ r p.1 p.2))
        + Real.sqrt d * (∫ r in (0:ℝ)..t, sdyE 2 d (sdyX Φ r p.1 p.2)) + Real.sqrt d * t := by
    rw [intervalIntegral.integral_add ((hE3.const_mul d).add (hE2.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_add (hE3.const_mul d) (hE2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    simp only [intervalIntegral.integral_const_mul, sub_zero, smul_eq_mul]
    ring
  unfold sdfj_F sdfj_B sdfj_A
  rw [← intervalIntegral.integral_sub (hWi1.add hWi2) (hW0i1.add hW0i2)]
  calc |∫ r in (0:ℝ)..t, ((sdyW χ d g Φ r p.1 p.2 + sdyW χ d g Φ r p.2 p.1)
          - (W0 r p.1 p.2 + W0 r p.2 p.1))|
      ≤ ∫ r in (0:ℝ)..t, 2 * C₁ * (d * sdyE 3 d (sdyX Φ r p.1 p.2)
          + Real.sqrt d * sdyE 2 d (sdyX Φ r p.1 p.2) + Real.sqrt d) := by
        refine sdfj_abs_int_le ht ((hWi1.add hWi2).sub (hW0i1.add hW0i2)) hg (fun r hr => ?_)
        have hrS : r ∈ softTimeInterval T := ⟨hr.1, hr.2.trans htT⟩
        have hR1 := hR r hrS p.1 p.2
        have hR2 := hR r hrS p.2 p.1
        rw [sdfcov_sdyE_swap 3 d Φ r p.1 p.2, sdfcov_sdyE_swap 2 d Φ r p.1 p.2] at hR2
        have e : (sdyW χ d g Φ r p.1 p.2 + sdyW χ d g Φ r p.2 p.1)
            - (W0 r p.1 p.2 + W0 r p.2 p.1)
            = (sdyW χ d g Φ r p.1 p.2 - W0 r p.1 p.2) + (sdyW χ d g Φ r p.2 p.1 - W0 r p.2 p.1) := by
          ring
        rw [e]
        calc |(sdyW χ d g Φ r p.1 p.2 - W0 r p.1 p.2) + (sdyW χ d g Φ r p.2 p.1 - W0 r p.2 p.1)|
            ≤ |sdyW χ d g Φ r p.1 p.2 - W0 r p.1 p.2| + |sdyW χ d g Φ r p.2 p.1 - W0 r p.2 p.1| :=
              abs_add_le _ _
          _ ≤ C₁ * (d * sdyE 3 d (sdyX Φ r p.1 p.2) + Real.sqrt d * sdyE 2 d (sdyX Φ r p.1 p.2)
                + Real.sqrt d) + C₁ * (d * sdyE 3 d (sdyX Φ r p.1 p.2)
                + Real.sqrt d * sdyE 2 d (sdyX Φ r p.1 p.2) + Real.sqrt d) := add_le_add hR1 hR2
          _ = 2 * C₁ * (d * sdyE 3 d (sdyX Φ r p.1 p.2)
                + Real.sqrt d * sdyE 2 d (sdyX Φ r p.1 p.2) + Real.sqrt d) := by ring
    _ = 2 * C₁ * ((∫ r in (0:ℝ)..t, d * sdyE 3 d (sdyX Φ r p.1 p.2))
          + Real.sqrt d * ((∫ r in (0:ℝ)..t, sdyE 2 d (sdyX Φ r p.1 p.2)) + t)) := by
        rw [intervalIntegral.integral_const_mul, hsplit]
        ring

end RieszChaos.ProofsB
