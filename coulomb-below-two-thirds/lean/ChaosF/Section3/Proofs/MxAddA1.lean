module

public import ChaosF.Section3.Proofs.MxPermA1
public import ChaosF.Section3.Proofs.MxG2B
public import ChaosF.Section3.Proofs.MxG2A2
public import ChaosF.Section3.Proofs.MxG1B

/-! # Part F, Section 3: the additional test, first half (FILE MxAddA1, prefix `mxd7_`)

Scale facts (`mxd7_scales`), the pointwise lower bound of the `∂_x`-integrand of the additional test
(`mxd7_pt`, from `mx_ge_b3`, the annular term bounded by a constant), and the value and derivative
bounds of `mx_ge` (from `mx_ge_b1`), with the algebra of the final step (`mxd7_alg`, `mxd7_near`). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

lemma mxd7_sc_sq (e : ℝ) (N : ℕ) (hN : (0 : ℝ) ≤ N) : sc e N ^ 2 = sc (e * 2) N := by
  unfold sc; rw [Real.rpow_mul hN, Real.rpow_two]

lemma mxd7_pow32 (e : ℝ) (N : ℕ) (hN : (0 : ℝ) ≤ N) : sc e N ^ ((3 : ℝ) / 2) = sc (e * (3 / 2)) N := by
  unfold sc; rw [Real.rpow_mul hN]

/-- One class: the three scale inequalities for large `N`. -/
lemma mxd7_scale_κ (κ : Cls) : ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
    mx_hh N κ ≤ sc eH N * sc eWr N ∧ mx_hh N κ ≤ sc eWr N ^ 2 ∧
      100 * mx_hh N κ * (sc eW N) ^ ((3 : ℝ) / 2) ≤ mx_bcl N κ := by
  obtain ⟨A, hA⟩ := mx_absorb 1 (mx_ehh κ) (eH + eWr) (by linarith [(mx_exps κ).2.2.2.1])
  obtain ⟨B, hB⟩ := mx_absorb 1 (mx_ehh κ) (eWr * 2) (by linarith [(mx_exps κ).2.1])
  obtain ⟨C, hC⟩ := mx_absorb 100 (mx_ehh κ + eW * (3 / 2)) (mx_ebb κ)
    (by linarith [(mx_exps κ).2.2.2.2.2.2.1])
  refine ⟨max 1 (max A (max B C)), fun N hN => ?_⟩
  have hA' : A ≤ max 1 (max A (max B C)) := (le_max_left _ _).trans (le_max_right _ _)
  have hB' : B ≤ max 1 (max A (max B C)) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hC' : C ≤ max 1 (max A (max B C)) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have h1 : A ≤ N := hA'.trans hN
  have h2 : B ≤ N := hB'.trans hN
  have h3 : C ≤ N := hC'.trans hN
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN1
  have hN0 : (0 : ℝ) ≤ N := hNp.le
  have eA := hA N h1
  have eB := hB N h2
  have eC := hC N h3
  rw [one_mul] at eA eB
  rw [mx_hh_eq, mx_bcl_eq, mxd7_pow32 eW N hN0, mxd7_sc_sq eWr N hN0, mx_sc_add eH eWr N hNp]
  refine ⟨eA, eB, ?_⟩
  rw [mul_assoc, mx_sc_add (mx_ehh κ) (eW * (3 / 2)) N hNp]
  exact eC

lemma mxd7_scales : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ κ : Cls,
    mx_hh N κ ≤ sc eH N * sc eWr N ∧ mx_hh N κ ≤ sc eWr N ^ 2 ∧
      100 * mx_hh N κ * (sc eW N) ^ ((3 : ℝ) / 2) ≤ mx_bcl N κ := by
  obtain ⟨N1, h1⟩ := mxd7_scale_κ .primary
  obtain ⟨N2, h2⟩ := mxd7_scale_κ .medium
  obtain ⟨N3, h3⟩ := mxd7_scale_κ .secondary
  refine ⟨max N1 (max N2 N3), fun N hN κ => ?_⟩
  have e1 : N1 ≤ N := le_trans (le_max_left _ _) hN
  have e2 : N2 ≤ N := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hN
  have e3 : N3 ≤ N := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hN
  cases κ
  · exact h1 N e1
  · exact h2 N e2
  · exact h3 N e3

/-- The reference velocity factor: `|v| √c_{Wr}(v) ≤ 1`. -/
lemma mxd7_vc (Wr : ℝ) (v : Pos) (hWr : 0 < Wr) : ‖v‖ * √(mx_c Wr v) ≤ 1 := by
  have hc0 : 0 ≤ mx_c Wr v := by unfold mx_c; positivity
  have hsq : √(mx_c Wr v) ^ 2 = mx_c Wr v := Real.sq_sqrt hc0
  have hpos : 0 < Wr ^ 2 + ‖v‖ ^ 2 := by positivity
  have hcle : ‖v‖ ^ 2 * mx_c Wr v ≤ 1 := by
    unfold mx_c; rw [mul_inv_le_iff₀ hpos]; nlinarith
  nlinarith [mul_nonneg (norm_nonneg v) (Real.sqrt_nonneg (mx_c Wr v))]

/-- `√c_{Wr}(v) ≤ 1/Wr` and `c_{Wr}(v) ≤ 1/Wr²`. -/
lemma mxd7_sqrtc (Wr W : ℝ) (v : Pos) (hWr : 0 < Wr) (hWWr : Wr ≤ W) :
    √(mx_c Wr v) ≤ 1 / Wr ∧ mx_c Wr v ≤ (Wr ^ 2)⁻¹ := by
  have h : mx_c Wr v ≤ (Wr ^ 2)⁻¹ := by
    unfold mx_c
    exact inv_anti₀ (by positivity) (by nlinarith [sq_nonneg ‖v‖])
  refine ⟨?_, h⟩
  calc √(mx_c Wr v) ≤ √((1 / Wr) ^ 2) := by
        apply Real.sqrt_le_sqrt
        rw [one_div, inv_pow]; exact h
    _ = 1 / Wr := Real.sqrt_sq (by positivity)

/-- The pointwise lower bound of the `∂_x`-integrand of the additional test, for one source.
The annular term is bounded by the constant `C L (s² Γ)/(2 hh)`, the velocity provision as in `mxa_PtStmt`. -/
def mxd7_PtStmt (c₁ C : ℝ) : Prop :=
  ∀ (M : ℕ) (vs W Wr hh A0 bb ε s2 : ℝ) (xr vr e : Pos),
    0 < W → W ≤ 1 → 0 < Wr → Wr ≤ W → 0 ≤ vs → 0 ≤ A0 → 0 < bb → 0 < hh → 0 < ε → 0 ≤ s2 →
    (∀ v : Pos, ‖v‖ ≤ 2 * W → 2 * hh ≤ mx_pw hh A0 bb W v) →
    (‖xr‖ ≤ 2 * mx_pw hh A0 bb W vr → C * (1 + Real.log (1 + 8 * hh / ε)) * ‖e‖ ≤ ‖vr‖) →
    c₁ * (s2 * mx_Fe vs W Wr M vr * ‖vr‖ ^ 2 / (ε + ‖xr‖) *
        (if ‖xr‖ ≤ mx_pw hh A0 bb W vr then 1 else 0))
      - C * (1 + Real.log (1 + 8 * hh / ε)) * (s2 * mx_Gam vs W M vr / (2 * hh)) *
        (if ‖xr‖ ≤ 2 * mx_pw hh A0 bb W vr then 1 else 0)
      ≤ fderiv ℝ (fun x' => mx_ge vs W Wr M hh A0 bb ε s2 x' vr) xr (vr - e)

/-- The pointwise lower bound, from `mx_ge_b3`. -/
lemma mxd7_pt : ∃ c₁ C : ℝ, 0 < c₁ ∧ 0 ≤ C ∧ mxd7_PtStmt c₁ C := by
  obtain ⟨c₁, C₀, hc, hG⟩ := mx_ge_b3
  refine ⟨c₁, max C₀ 0, hc, le_max_right _ _, ?_⟩
  intro M vs W Wr hh A0 bb ε s2 xr vr e hW hW1 hWr hWW hvs hA0 hb hh0 hε hs2 hpw hprov
  have hK0 : 0 ≤ 1 + Real.log (1 + 8 * hh / ε) := by
    have : 0 ≤ Real.log (1 + 8 * hh / ε) := Real.log_nonneg (by
      have : 0 ≤ 8 * hh / ε := by positivity
      linarith)
    linarith
  have hpw0 : 0 < mx_pw hh A0 bb W vr := mx_pw_pos hh A0 bb W hh0 hA0 hb hW vr
  have hGam0 : 0 ≤ mx_Gam vs W M vr := by
    unfold mx_Gam
    apply inv_nonneg.mpr
    apply pow_nonneg
    have : 0 ≤ vs ^ 2 * (W ^ 2 + ‖vr‖ ^ 2) := by positivity
    linarith
  have hc0 : 0 ≤ mx_c Wr vr := by unfold mx_c; positivity
  by_cases hx : ‖xr‖ ≤ 2 * mx_pw hh A0 bb W vr
  · have hC : C₀ * (1 + Real.log (1 + 8 * hh / ε)) * ‖e‖ ≤ ‖vr‖ :=
      le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hK0)
        (norm_nonneg e)) (hprov hx)
    have hg := hG M vs W Wr hh A0 bb ε s2 xr vr e hW hW1 hWr hWW hvs hA0 hb hh0 hε hs2 hC
    have hX : 0 ≤ (1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M vr := by positivity
    have hann : C₀ * (1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M vr * ‖vr‖ *
        √(mx_c Wr vr) / mx_pw hh A0 bb W vr *
          (if mx_pw hh A0 bb W vr ≤ ‖xr‖ ∧ ‖xr‖ ≤ 2 * mx_pw hh A0 bb W vr ∧ ‖vr‖ ≤ 2 * W then 1 else 0)
        ≤ max C₀ 0 * (1 + Real.log (1 + 8 * hh / ε)) * (s2 * mx_Gam vs W M vr / (2 * hh)) *
          (if ‖xr‖ ≤ 2 * mx_pw hh A0 bb W vr then 1 else 0) := by
      by_cases h3 : mx_pw hh A0 bb W vr ≤ ‖xr‖ ∧ ‖xr‖ ≤ 2 * mx_pw hh A0 bb W vr ∧ ‖vr‖ ≤ 2 * W
      · rw [if_pos h3, if_pos hx]
        have hp2 : 2 * hh ≤ mx_pw hh A0 bb W vr := hpw vr h3.2.2
        have ha : ‖vr‖ * √(mx_c Wr vr) ≤ 1 := mxd7_vc Wr vr hWr
        have ha0 : 0 ≤ ‖vr‖ * √(mx_c Wr vr) := by positivity
        have hq : ‖vr‖ * √(mx_c Wr vr) / mx_pw hh A0 bb W vr ≤ 1 / (2 * hh) := by
          rw [div_le_div_iff₀ hpw0 (by positivity)]; nlinarith
        have hY : 0 ≤ (1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M vr *
            (‖vr‖ * √(mx_c Wr vr) / mx_pw hh A0 bb W vr) := mul_nonneg hX (div_nonneg ha0 hpw0.le)
        have hZ : (1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M vr *
            (‖vr‖ * √(mx_c Wr vr) / mx_pw hh A0 bb W vr) ≤
            (1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M vr * (1 / (2 * hh)) :=
          mul_le_mul_of_nonneg_left hq hX
        have hC0 : C₀ * ((1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M vr *
            (‖vr‖ * √(mx_c Wr vr) / mx_pw hh A0 bb W vr)) ≤
            max C₀ 0 * ((1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M vr *
            (‖vr‖ * √(mx_c Wr vr) / mx_pw hh A0 bb W vr)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hY
        have hC1 : max C₀ 0 * ((1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M vr *
            (‖vr‖ * √(mx_c Wr vr) / mx_pw hh A0 bb W vr)) ≤
            max C₀ 0 * ((1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M vr * (1 / (2 * hh))) :=
          mul_le_mul_of_nonneg_left hZ (le_max_right _ _)
        have e1 : C₀ * (1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M vr * ‖vr‖ *
            √(mx_c Wr vr) / mx_pw hh A0 bb W vr * 1 = C₀ * ((1 + Real.log (1 + 8 * hh / ε)) * s2 *
            mx_Gam vs W M vr * (‖vr‖ * √(mx_c Wr vr) / mx_pw hh A0 bb W vr)) := by ring
        have e2 : max C₀ 0 * (1 + Real.log (1 + 8 * hh / ε)) * (s2 * mx_Gam vs W M vr / (2 * hh)) * 1 =
            max C₀ 0 * ((1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M vr * (1 / (2 * hh))) := by
          ring
        rw [e1, e2]; linarith
      · rw [if_neg h3]
        have : 0 ≤ max C₀ 0 * (1 + Real.log (1 + 8 * hh / ε)) * (s2 * mx_Gam vs W M vr / (2 * hh)) *
            (if ‖xr‖ ≤ 2 * mx_pw hh A0 bb W vr then (1 : ℝ) else 0) := by
          have : 0 ≤ s2 * mx_Gam vs W M vr / (2 * hh) := by positivity
          split_ifs <;> positivity
        simpa using this
    have e1 : c₁ * (s2 * mx_Fe vs W Wr M vr * ‖vr‖ ^ 2 / (ε + ‖xr‖) *
        (if ‖xr‖ ≤ mx_pw hh A0 bb W vr then 1 else 0)) =
        c₁ * s2 * mx_Fe vs W Wr M vr * ‖vr‖ ^ 2 / (ε + ‖xr‖) *
        (if ‖xr‖ ≤ mx_pw hh A0 bb W vr then 1 else 0) := by ring
    rw [e1]
    linarith [hg, hann]
  · have hev : (fun x' => mx_ge vs W Wr M hh A0 bb ε s2 x' vr) =ᶠ[𝓝 xr] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (not_le.mp hx)] with y hy
      exact mx_ge_zero vs W Wr M hh A0 bb ε s2 hW hA0 hb hh0 y vr (Or.inl (le_of_lt hy))
    have hd : fderiv ℝ (fun x' => mx_ge vs W Wr M hh A0 bb ε s2 x' vr) xr = 0 := by
      rw [hev.fderiv_eq]; simp
    have hI1 : (if ‖xr‖ ≤ mx_pw hh A0 bb W vr then (1 : ℝ) else 0) = 0 :=
      if_neg (fun h => by linarith [not_le.mp hx])
    have hI2 : (if ‖xr‖ ≤ 2 * mx_pw hh A0 bb W vr then (1 : ℝ) else 0) = 0 := if_neg hx
    rw [hd, hI1, hI2]
    simp

/-- The value bound and the velocity-derivative bound of `mx_ge` (from `mx_ge_b1`). -/
lemma mxd7_ge_bounds (M : ℕ) : ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ (vs W Wr hh A0 bb ε s2 : ℝ) (x v : Pos),
    0 < W → 0 < Wr → Wr ≤ W → W ≤ 1 → 0 ≤ vs → 0 ≤ A0 → 0 < bb → 0 < hh → 0 < ε → 0 ≤ s2 →
    ‖mx_ge vs W Wr M hh A0 bb ε s2 x v‖ ≤
      Cb * (1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M v * √(mx_c Wr v) *
        (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v ∧ ‖v‖ ≤ 2 * W then 1 else 0) ∧
    ∀ w : Pos, ‖fderiv ℝ (fun v' => mx_ge vs W Wr M hh A0 bb ε s2 x v') v w‖ ≤
      Cb * (1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M v * mx_c Wr v *
        (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v ∧ ‖v‖ ≤ 2 * W then 1 else 0) * ‖w‖ := by
  obtain ⟨Cb, hCb⟩ := mx_ge_b1 M
  refine ⟨max Cb 0, le_max_right _ _, ?_⟩
  intro vs W Wr hh A0 bb ε s2 x v hW hWr hWW hW1 hvs hA hb hh0 hε hs2
  have hL : 0 ≤ 1 + Real.log (1 + 8 * hh / ε) := by
    have : 0 ≤ Real.log (1 + 8 * hh / ε) := Real.log_nonneg (by
      have : 0 ≤ 8 * hh / ε := by positivity
      linarith)
    linarith
  have hGam0 : 0 ≤ mx_Gam vs W M v := by
    unfold mx_Gam
    apply inv_nonneg.mpr
    apply pow_nonneg
    have : 0 ≤ vs ^ 2 * (W ^ 2 + ‖v‖ ^ 2) := by positivity
    linarith
  have hc0 : 0 ≤ mx_c Wr v := by unfold mx_c; positivity
  have hite : ∀ P : Prop, ∀ [Decidable P], (0 : ℝ) ≤ (if P then 1 else 0) := fun P _ => by
    split_ifs <;> norm_num
  have hY : 0 ≤ (1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M v := by positivity
  have hite : ∀ P : Prop, ∀ [Decidable P], (0 : ℝ) ≤ (if P then 1 else 0) := fun P _ => by
    split_ifs <;> norm_num
  have hY : 0 ≤ (1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M v := by positivity
  constructor
  · have h := hCb vs W Wr hh A0 bb ε s2 x v 0 hW hWr hWW hW1 hvs hA hb hh0 hε hs2 (by norm_num)
    rw [norm_iteratedFDeriv_zero, pow_one] at h
    have hT : 0 ≤ (1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M v * √(mx_c Wr v) *
        (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v ∧ ‖v‖ ≤ 2 * W then (1 : ℝ) else 0) :=
      mul_nonneg (mul_nonneg hY (Real.sqrt_nonneg _)) (hite _)
    calc ‖mx_ge vs W Wr M hh A0 bb ε s2 x v‖
        ≤ Cb * ((1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M v * √(mx_c Wr v) *
          (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v ∧ ‖v‖ ≤ 2 * W then (1 : ℝ) else 0)) :=
          le_of_le_of_eq h (by ring)
      _ ≤ max Cb 0 * ((1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M v * √(mx_c Wr v) *
          (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v ∧ ‖v‖ ≤ 2 * W then (1 : ℝ) else 0)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hT
      _ = max Cb 0 * (1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M v * √(mx_c Wr v) *
          (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v ∧ ‖v‖ ≤ 2 * W then (1 : ℝ) else 0) := by ring
  · intro w
    have h := hCb vs W Wr hh A0 bb ε s2 x v 1 hW hWr hWW hW1 hvs hA hb hh0 hε hs2 (by norm_num)
    rw [norm_iteratedFDeriv_one] at h
    have hp : √(mx_c Wr v) ^ (1 + 1) = mx_c Wr v := by
      rw [show (1 : ℕ) + 1 = 2 from rfl, pow_two, Real.mul_self_sqrt hc0]
    rw [hp] at h
    have hT : 0 ≤ (1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M v * mx_c Wr v *
        (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v ∧ ‖v‖ ≤ 2 * W then (1 : ℝ) else 0) :=
      mul_nonneg (mul_nonneg hY hc0) (hite _)
    have hop := (fderiv ℝ (fun v' => mx_ge vs W Wr M hh A0 bb ε s2 x v') v).le_opNorm w
    calc ‖fderiv ℝ (fun v' => mx_ge vs W Wr M hh A0 bb ε s2 x v') v w‖
        ≤ ‖fderiv ℝ (fun v' => mx_ge vs W Wr M hh A0 bb ε s2 x v') v‖ * ‖w‖ := hop
      _ ≤ Cb * ((1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M v * mx_c Wr v *
          (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v ∧ ‖v‖ ≤ 2 * W then (1 : ℝ) else 0)) * ‖w‖ :=
          mul_le_mul_of_nonneg_right (le_of_le_of_eq h (by ring)) (norm_nonneg w)
      _ ≤ max Cb 0 * ((1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M v * mx_c Wr v *
          (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v ∧ ‖v‖ ≤ 2 * W then (1 : ℝ) else 0)) * ‖w‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hT) (norm_nonneg w)
      _ = max Cb 0 * (1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M v * mx_c Wr v *
          (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v ∧ ‖v‖ ≤ 2 * W then (1 : ℝ) else 0) * ‖w‖ := by ring

/-- The sum over the particles of the counting sum of `mxd_SumStmt` (speed cut removed for `‖q‖ ≤ N³`). -/
lemma mxd7_near {N : ℕ} (x : mx_Par N) (M : ℕ) (Cs : ℝ) (ps : ℕ) (hN2 : 2 ≤ N)
    (hspd : ∀ j ∈ x.J, ∀ u ∈ Icc 0 x.t, ‖(x.D.bar u j).2‖ ≤ (N : ℝ) ^ 4 / 2)
    (hs : ∀ u ∈ Icc 0 x.t, ∀ q : Phase, ‖q‖ ≤ (N : ℝ) ^ 6 →
      ∑ j ∈ x.J, (if ‖q.1 - x.X j u‖ ≤ 2 * x.pwv (q.2 - x.V j u) ∧ ‖q.2 - x.V j u‖ ≤ (N : ℝ) ^ 4
        then x.Gam M (q.2 - x.V j u) else 0) ≤ Cs * logScale N ^ ps) :
    ∀ u ∈ Icc 0 x.t, ∀ q : Phase, ‖q‖ ≤ (N : ℝ) ^ 3 →
      ∑ j ∈ x.J, (if ‖q.1 - x.X j u‖ ≤ 2 * x.pwv (q.2 - x.V j u) then x.Gam M (q.2 - x.V j u) else 0)
        ≤ Cs * logScale N ^ ps := by
  intro u hu q hq
  have hN : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hq6 : ‖q‖ ≤ (N : ℝ) ^ 6 := by
    refine hq.trans ?_
    have : (N : ℝ) ^ 3 ≤ (N : ℝ) ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
    exact this
  refine le_trans (le_of_eq ?_) (hs u hu q hq6)
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have h2 : ‖q.2‖ ≤ (N : ℝ) ^ 3 := (norm_snd_le q).trans hq
  have hV := hspd j hj u hu
  have hsp : ‖q.2 - x.V j u‖ ≤ (N : ℝ) ^ 4 := by
    have hVd : x.V j u = (x.D.bar (max u 0) j).2 := rfl
    have hmax : max u 0 = u := max_eq_left hu.1
    have hV' : ‖x.V j u‖ ≤ (N : ℝ) ^ 4 / 2 := by
      unfold mx_Par.V; rw [hmax]; exact hV
    have hd := norm_sub_le q.2 (x.V j u)
    have h3 : (N : ℝ) ^ 3 + (N : ℝ) ^ 4 / 2 ≤ (N : ℝ) ^ 4 := by
      have : (N : ℝ) ^ 3 * 2 ≤ (N : ℝ) ^ 4 := by nlinarith [pow_pos (by linarith : (0 : ℝ) < N) 3]
      linarith
    linarith
  simp only [hsp, and_true]

/-- The algebra of the additional test: from `c₁ Q + P ≤ L^p X` (`Q ≥ 0`) one gets `Q ≤ C L^p X - C P`. -/
lemma mxd7_alg {Q P X L c₁ : ℝ} {p : ℕ} (hc : 0 < c₁) (hQ : 0 ≤ Q)
    (h : c₁ * Q + P ≤ L ^ p * X) :
    Q ≤ max (1 / c₁) 1 * L ^ p * X - max (1 / c₁) 1 * P := by
  set C := max (1 / c₁) 1 with hCdef
  have hC0 : 0 ≤ C := le_trans zero_le_one (le_max_right _ _)
  have hCc : 1 ≤ C * c₁ := by
    have h1 : 1 / c₁ ≤ C := le_max_left _ _
    have h2 : 1 ≤ C * c₁ := by
      have := mul_le_mul_of_nonneg_right h1 hc.le
      rwa [one_div, inv_mul_cancel₀ hc.ne'] at this
    exact h2
  have h1 : C * (c₁ * Q + P) ≤ C * (L ^ p * X) := mul_le_mul_of_nonneg_left h hC0
  have h3 : Q ≤ C * c₁ * Q := by nlinarith
  nlinarith

end ChaosF.Proofs
