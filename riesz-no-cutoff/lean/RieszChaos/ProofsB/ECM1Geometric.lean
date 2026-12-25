module
public import RieszChaos.Proofs.Centring
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Calculus

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB.M6

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB


/-- MVT for a C¹ curve with bounded derivative: `‖V r - V a‖ ≤ M (r - a)`. -/
lemma m4_norm_sub_le_of_deriv {V G : ℝ → Pos} {a b M : ℝ} (hab : a ≤ b)
    (hV : ∀ r ∈ Set.Icc a b, HasDerivWithinAt V (G r) (Set.Icc a b) r)
    (hG : ∀ r ∈ Set.Icc a b, ‖G r‖ ≤ M) {r : ℝ} (hr : r ∈ Set.Icc a b) :
    ‖V r - V a‖ ≤ M * (r - a) := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := V) (f' := G) (s := Set.Icc a b) (x := a) (y := r) hV hG (convex_Icc a b)
    ⟨le_rfl, hab⟩ hr
  rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hr.1)] at h

/-- **Crossing-time lemma.**  A curve `X` with `X' = V`, `|V'| ≤ M`, staying in the ball
of radius `A` and moving with speed `≥ v > 0`, spends at most `4A/v` time there, provided
`8 A M < v²` (curvature radius larger than the ball). -/
theorem m4_crossing_time_le {X V G : ℝ → Pos} {a b A v M : ℝ}
    (hab : a ≤ b) (hA : 0 < A) (hv : 0 < v) (hM : 0 ≤ M)
    (hX : ∀ r ∈ Set.Icc a b, HasDerivWithinAt X (V r) (Set.Icc a b) r)
    (hV : ∀ r ∈ Set.Icc a b, HasDerivWithinAt V (G r) (Set.Icc a b) r)
    (hG : ∀ r ∈ Set.Icc a b, ‖G r‖ ≤ M)
    (hbound : ∀ r ∈ Set.Icc a b, ‖X r‖ ≤ A)
    (hfast : ∀ r ∈ Set.Icc a b, v ≤ ‖V r‖)
    (hcurv : 8 * A * M < v ^ 2) :
    b - a ≤ 4 * A / v := by
  -- replace `M` by a positive bound
  set M' : ℝ := max M (v ^ 2 / (16 * A)) with hM'def
  have hM'pos : 0 < M' := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hM0' : 0 ≤ M' := hM'pos.le
  have hG' : ∀ r ∈ Set.Icc a b, ‖G r‖ ≤ M' := fun r hr => (hG r hr).trans (le_max_left _ _)
  have hcurv' : 8 * A * M' < v ^ 2 := by
    have h1 : 8 * A * M' = max (8 * A * M) (8 * A * (v ^ 2 / (16 * A))) := by
      rw [hM'def, mul_max_of_nonneg _ _ (by positivity)]
    rw [h1]
    have h2 : 8 * A * (v ^ 2 / (16 * A)) = v ^ 2 / 2 := by field_simp; ring
    rw [h2]
    exact max_lt hcurv (by nlinarith [sq_pos_of_pos hv])
  -- key step: on a subinterval of length `≤ v/(2M')` the bound holds
  have hstep : ∀ c : ℝ, a ≤ c → c ≤ b → c - a ≤ v / (2 * M') → c - a ≤ 4 * A / v := by
    intro c hac hcb hlen
    have hsub : Set.Icc a c ⊆ Set.Icc a b := Set.Icc_subset_Icc_right hcb
    have hXc : ∀ r ∈ Set.Icc a c, HasDerivWithinAt X (V r) (Set.Icc a c) r :=
      fun r hr => (hX r (hsub hr)).mono hsub
    have hVc : ∀ r ∈ Set.Icc a c, HasDerivWithinAt V (G r) (Set.Icc a c) r :=
      fun r hr => (hV r (hsub hr)).mono hsub
    have hGc : ∀ r ∈ Set.Icc a c, ‖G r‖ ≤ M' := fun r hr => hG' r (hsub hr)
    have hBc : ∀ r ∈ Set.Icc a c, ‖X r‖ ≤ A := fun r hr => hbound r (hsub hr)
    have hFc : ∀ r ∈ Set.Icc a c, v ≤ ‖V r‖ := fun r hr => hfast r (hsub hr)
    have hVa : v ≤ ‖V a‖ := hFc a ⟨le_rfl, hac⟩
    have hVa_pos : 0 < ‖V a‖ := lt_of_lt_of_le hv hVa
    set u : Pos := (‖V a‖)⁻¹ • V a with hudef
    have hunorm : ‖u‖ = 1 := by
      rw [hudef, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hVa_pos)]
      field_simp
    have hVu : ⟪V a, u⟫_ℝ = ‖V a‖ := by
      rw [hudef, inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp
    -- lower bound on `⟪V r, u⟫`
    have hlow : ∀ r ∈ Set.Icc a c, v / 2 ≤ ⟪V r, u⟫_ℝ := by
      intro r hr
      have hsub_r : r ∈ Set.Icc a b := hsub hr
      have hdiff : ‖V r - V a‖ ≤ M' * (r - a) :=
        m4_norm_sub_le_of_deriv hab hV hG' hsub_r
      have hrlen : r - a ≤ v / (2 * M') := by
        have h1 : r - a ≤ c - a := by linarith [hr.2]
        linarith
      have hMd : M' * (r - a) ≤ v / 2 := by
        calc M' * (r - a) ≤ M' * (v / (2 * M')) :=
              mul_le_mul_of_nonneg_left hrlen hM0'
          _ = v / 2 := by field_simp
      have hsplit : ⟪V r, u⟫_ℝ = ⟪V a, u⟫_ℝ + ⟪V r - V a, u⟫_ℝ := by
        rw [inner_sub_left]; ring
      have hcauchy : -(‖V r - V a‖) ≤ ⟪V r - V a, u⟫_ℝ := by
        have h1 := abs_real_inner_le_norm (V r - V a) u
        rw [hunorm, mul_one] at h1
        exact neg_le_of_abs_le h1
      rw [hsplit, hVu]
      linarith [hcauchy, hdiff, hMd, hVa]
    -- the projection is strictly increasing
    have hphi : ∀ r ∈ Set.Icc a c,
        HasDerivWithinAt (fun r => ⟪X r, u⟫_ℝ) ⟪V r, u⟫_ℝ (Set.Icc a c) r := by
      intro r hr
      have h1 := (hXc r hr).inner ℝ
        (hasDerivWithinAt_const (𝕜 := ℝ) r (Set.Icc a c) u :
          HasDerivWithinAt (fun _ : ℝ => u) (0 : Pos) (Set.Icc a c) r)
      simpa [inner_zero_right, zero_add] using h1
    have hlin : ∀ r ∈ Set.Icc a c,
        HasDerivWithinAt (fun r : ℝ => (v / 2) * r) (v / 2) (Set.Icc a c) r := by
      intro r _
      simpa using (hasDerivWithinAt_id r (Set.Icc a c)).const_mul (v / 2)
    have hpsi : ∀ r ∈ Set.Icc a c,
        HasDerivWithinAt (fun r => ⟪X r, u⟫_ℝ - (v / 2) * r) (⟪V r, u⟫_ℝ - v / 2)
          (Set.Icc a c) r := by
      intro r hr
      exact (hphi r hr).sub (hlin r hr)
    have hpsi_cont : ContinuousOn (fun r => ⟪X r, u⟫_ℝ - (v / 2) * r) (Set.Icc a c) := by
      intro r hr
      exact (hpsi r hr).continuousWithinAt
    have hderivIoo : ∀ x ∈ Set.Ioo a c,
        HasDerivAt (fun r => ⟪X r, u⟫_ℝ - (v / 2) * r) (⟪V x, u⟫_ℝ - v / 2) x := by
      intro x hx
      have hmem : x ∈ Set.Icc a c := ⟨hx.1.le, hx.2.le⟩
      exact (hpsi x hmem).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    have hbb : ⟪X c, u⟫_ℝ - (v / 2) * c ≥ ⟪X a, u⟫_ℝ - (v / 2) * a := by
      rcases eq_or_lt_of_le hac with heq | hlt
      · rw [← heq]
      · obtain ⟨rstar, hrstar, hslope⟩ :=
          exists_hasDerivAt_eq_slope (fun r => ⟪X r, u⟫_ℝ - (v / 2) * r)
            (fun r => ⟪V r, u⟫_ℝ - v / 2) hlt hpsi_cont hderivIoo
        have hnn : 0 ≤ (⟪X c, u⟫_ℝ - (v / 2) * c -
            (⟪X a, u⟫_ℝ - (v / 2) * a)) / (c - a) := by
          rw [← hslope]
          linarith [hlow rstar ⟨hrstar.1.le, hrstar.2.le⟩]
        have hca : 0 < c - a := by linarith
        rcases div_nonneg_iff.mp hnn with h | h
        · linarith [h.1]
        · exfalso; linarith [h.2, hca]
    have hba : |⟪X c, u⟫_ℝ - ⟪X a, u⟫_ℝ| ≤ 2 * A := by
      have h1 : |⟪X c, u⟫_ℝ| ≤ A := by
        have := abs_real_inner_le_norm (X c) u
        rw [hunorm, mul_one] at this
        exact this.trans (hBc c ⟨hac, le_rfl⟩)
      have h2 : |⟪X a, u⟫_ℝ| ≤ A := by
        have := abs_real_inner_le_norm (X a) u
        rw [hunorm, mul_one] at this
        exact this.trans (hBc a ⟨le_rfl, hac⟩)
      linarith [abs_sub (⟪X c, u⟫_ℝ) (⟪X a, u⟫_ℝ), h1, h2]
    have hdiff2 : (v / 2) * (c - a) ≤ 2 * A := by nlinarith [hba, hbb, abs_le.mp hba]
    have hvpos : 0 < v / 2 := by linarith
    rw [le_div_iff₀ hv]
    nlinarith [hdiff2]
  -- conclusion
  have hmin : min (b - a) (v / (2 * M')) ≤ 4 * A / v := by
    rcases le_total (b - a) (v / (2 * M')) with hle | hle
    · have h := hstep b hab le_rfl hle
      rwa [min_eq_left hle]
    · have hv' : 0 < v / (2 * M') := by positivity
      have h := hstep (a + v / (2 * M')) (by linarith) (by linarith) (by ring_nf; linarith)
      have heq : a + v / (2 * M') - a = v / (2 * M') := by ring
      rw [heq] at h
      rwa [min_eq_right hle]
  have hgt : 4 * A / v < v / (2 * M') := by
    rw [div_lt_div_iff₀ hv (by positivity)]
    nlinarith [hcurv']
  by_contra hcon
  push Not at hcon
  have h1 : 4 * A / v < min (b - a) (v / (2 * M')) := lt_min hcon hgt
  linarith [hmin]



/-- **Comparison principle.**  If `f` is `C¹` on `[c,d]` with `f(c) = 0`, `f'(c) = 0`,
`f'' + q f ≥ 0` on `[c,d]` and `d ≤ c + π/√q`, then `f ≥ 0` on `[c,d]`. -/
theorem m4_cmp_nonneg {f f1 f2 : ℝ → ℝ} {c d q M : ℝ} (hq : 0 < q) (hcd : c < d)
    (hd : d ≤ c + Real.pi / Real.sqrt q)
    (hf : ∀ r ∈ Set.Icc c d, HasDerivWithinAt f (f1 r) (Set.Icc c d) r)
    (hf1 : ∀ r ∈ Set.Icc c d, HasDerivWithinAt f1 (f2 r) (Set.Icc c d) r)
    (hf2 : ∀ r ∈ Set.Ioo c d, -q * f r ≤ f2 r)
    (hbdd : ∀ r ∈ Set.Icc c d, |f2 r| ≤ M) (hM : 0 ≤ M)
    (hfc : f c = 0) (hf1c : f1 c = 0) :
    ∀ r ∈ Set.Icc c d, 0 ≤ f r := by
  have hcont : ContinuousOn f (Set.Icc c d) := fun r hr => (hf r hr).continuousWithinAt
  have hcont1 : ContinuousOn f1 (Set.Icc c d) := fun r hr => (hf1 r hr).continuousWithinAt
  -- second-order bound on `f`
  have hf_le : ∀ r ∈ Set.Icc c d, |f r| ≤ M * (r - c) ^ 2 := by
    intro r hr
    rcases eq_or_lt_of_le hr.1 with hrc | hrc
    · rw [← hrc, hfc, sub_self, zero_pow two_ne_zero, mul_zero, abs_zero]
    · have hcont' : ContinuousOn f (Set.Icc c r) :=
        hcont.mono (Set.Icc_subset_Icc_right hr.2)
      have hder : ∀ x ∈ Set.Ioo c r, HasDerivAt f (f1 x) x := fun x hx =>
        (hf x ⟨hx.1.le, le_trans hx.2.le hr.2⟩).hasDerivAt
          (Icc_mem_nhds hx.1 (lt_of_lt_of_le hx.2 hr.2))
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f1 hrc hcont' hder
      have h1 : f r - f c = f1 ξ * (r - c) := by
        rw [hslope]; field_simp
      rw [hfc, sub_zero] at h1
      rw [h1, abs_mul, abs_of_nonneg (by linarith [hξ.1] : 0 ≤ r - c)]
      -- bound `|f1 ξ|`
      have hf1_le : |f1 ξ| ≤ M * (ξ - c) := by
        have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := f1) (f' := f2) (s := Set.Icc c d) (x := c) (y := ξ)
          hf1 (fun x hx => by
            rw [Real.norm_eq_abs]; exact hbdd x hx)
          (convex_Icc c d) ⟨le_rfl, hcd.le⟩ ⟨hξ.1.le, le_trans hξ.2.le hr.2⟩
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hξ.1.le)] at h
        rw [hf1c, sub_zero] at h
        exact h
      calc |f1 ξ| * (r - c) ≤ (M * (ξ - c)) * (r - c) :=
            mul_le_mul_of_nonneg_right hf1_le (by linarith [hξ.1])
        _ ≤ (M * (r - c)) * (r - c) := by
            have : ξ - c ≤ r - c := by linarith [hξ.2]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hM)
              (by linarith [hξ.1])
        _ = M * (r - c) ^ 2 := by ring
  -- the sine test function and the Wronskian
  set sq : ℝ := Real.sqrt q with hsq
  have hsq_pos : 0 < sq := Real.sqrt_pos.mpr hq
  have hsq_sq : sq ^ 2 = q := Real.sq_sqrt hq.le
  set s : ℝ → ℝ := fun r => Real.sin (sq * (r - c)) with hsdef
  have hspos : ∀ r ∈ Set.Ioo c d, 0 < s r := by
    intro r hr
    have h1 : 0 < sq * (r - c) := mul_pos hsq_pos (by linarith [hr.1])
    have h2 : sq * (r - c) < Real.pi := by
      have hle : d - c ≤ Real.pi / sq := by
        have := hd
        have hpi : Real.pi / Real.sqrt q = Real.pi / sq := rfl
        linarith
      have hrc : r - c < Real.pi / sq := lt_of_lt_of_le (by linarith [hr.2]) hle
      calc sq * (r - c) < sq * (Real.pi / sq) := mul_lt_mul_of_pos_left hrc hsq_pos
        _ = Real.pi := by field_simp
    exact Real.sin_pos_of_pos_of_lt_pi h1 h2
  have hs_deriv : ∀ r : ℝ, HasDerivAt s (sq * Real.cos (sq * (r - c))) r := by
    intro r
    have h1 : HasDerivAt (fun r : ℝ => sq * (r - c)) sq r := by
      have h := ((hasDerivAt_id r).sub_const c).const_mul sq
      simpa using h
    have h2 := h1.sin
    rw [hsdef]
    simpa [mul_comm] using h2
  -- Wronskian
  have hWderiv : ∀ r ∈ Set.Ioo c d,
      HasDerivAt (fun r => f1 r * s r - f r * (sq * Real.cos (sq * (r - c))))
        ((f2 r + q * f r) * s r) r := by
    intro r hr
    have h1 : HasDerivAt (fun r => f1 r * s r)
        (f2 r * s r + f1 r * (sq * Real.cos (sq * (r - c)))) r :=
      ((hf1 r ⟨hr.1.le, hr.2.le⟩).hasDerivAt (Icc_mem_nhds hr.1 hr.2)).mul (hs_deriv r)
    have hcos : HasDerivAt (fun r => sq * Real.cos (sq * (r - c)))
        (-(sq * sq * Real.sin (sq * (r - c)))) r := by
      have hlin : HasDerivAt (fun r : ℝ => sq * (r - c)) sq r := by
        have h := ((hasDerivAt_id r).sub_const c).const_mul sq
        simpa using h
      have h2 := (Real.hasDerivAt_cos (sq * (r - c))).comp r hlin
      have h3 := h2.const_mul sq
      have heq : sq * (-Real.sin (sq * (r - c)) * sq) =
          -(sq * sq * Real.sin (sq * (r - c))) := by ring
      rwa [heq] at h3
    have h2 : HasDerivAt (fun r => f r * (sq * Real.cos (sq * (r - c))))
        (f1 r * (sq * Real.cos (sq * (r - c))) + f r * (-(sq * sq * Real.sin (sq * (r - c))))) r :=
      ((hf r ⟨hr.1.le, hr.2.le⟩).hasDerivAt (Icc_mem_nhds hr.1 hr.2)).mul hcos
    have h := h1.sub h2
    convert h using 1
    rw [hsdef, ← hsq_sq]
    ring
  have hWnonneg : ∀ r ∈ Set.Ioo c d, 0 ≤ f1 r * s r - f r * (sq * Real.cos (sq * (r - c))) := by
    intro r hr
    obtain ⟨ρ, hρ, hslope⟩ := exists_hasDerivAt_eq_slope
      (fun x => f1 x * s x - f x * (sq * Real.cos (sq * (x - c))))
      (fun x => (f2 x + q * f x) * s x) hr.1
      (by
        apply ContinuousOn.sub
        · exact (hcont1.mono (Set.Icc_subset_Icc_right hr.2.le)).mul
            (by
              have : Continuous (fun x : ℝ => Real.sin (sq * (x - c))) := by fun_prop
              exact this.continuousOn)
        · exact (hcont.mono (Set.Icc_subset_Icc_right hr.2.le)).mul
            (by fun_prop))
      (fun x hx => hWderiv x ⟨hx.1, lt_trans hx.2 hr.2⟩)
    have hnn : 0 ≤ (f2 ρ + q * f ρ) * s ρ := by
      have h1 : 0 ≤ f2 ρ + q * f ρ := by linarith [hf2 ρ ⟨hρ.1, lt_trans hρ.2 hr.2⟩]
      exact mul_nonneg h1 (hspos ρ ⟨hρ.1, lt_trans hρ.2 hr.2⟩).le
    have hWc : f1 c * s c - f c * (sq * Real.cos (sq * (c - c))) = 0 := by
      simp [hsdef, hfc, hf1c]
    rw [hslope, hWc, sub_zero] at hnn
    rcases div_nonneg_iff.mp hnn with h | h
    · exact h.1
    · exfalso; linarith [h.2, hr.1]
  -- the quotient `G = f / s` is monotone and tends to `0` at `c+`
  set G : ℝ → ℝ := fun r => f r / s r with hGdef
  have hGderiv : ∀ r ∈ Set.Ioo c d,
      HasDerivAt G ((f1 r * s r - f r * (sq * Real.cos (sq * (r - c)))) / (s r) ^ 2) r := by
    intro r hr
    have h := ((hf r ⟨hr.1.le, hr.2.le⟩).hasDerivAt (Icc_mem_nhds hr.1 hr.2)).div
      (hs_deriv r) (ne_of_gt (hspos r hr))
    convert h using 1
  have hGmono : MonotoneOn G (Set.Ioo c d) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo c d) ?_ ?_ ?_
    · intro r hr
      exact (hGderiv r hr).continuousAt.continuousWithinAt
    · intro r hr
      exact (hGderiv r (interior_subset hr)).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [(hGderiv r (interior_subset hr)).deriv]
      exact div_nonneg (hWnonneg r (interior_subset hr)) (sq_nonneg _)
  have hGlim : Tendsto G (𝓝[>] c) (𝓝 0) := by
    have hmin_gt : c < min d (c + 1 / sq) := by
      have h1 : c < c + 1 / sq := by
        have hpos : 0 < 1 / sq := by positivity
        linarith
      exact lt_min hcd h1
    have hev : ∀ᶠ r in 𝓝[>] c, r ∈ Set.Ioo c (min d (c + 1 / sq)) := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [Ioo_mem_nhds (show c - 1 < c by linarith)
        (show c < c + (min d (c + 1 / sq) - c) / 2 by linarith)] with r hr hrc
      exact ⟨hrc, by linarith [hr.2]⟩
    have hbound : ∀ᶠ r in 𝓝[>] c, ‖G r‖ ≤ (6 * M / (5 * sq)) * (r - c) := by
      filter_upwards [hev, self_mem_nhdsWithin] with r hr hrc
      have hrc' : c < r := hrc
      have hrIoo : r ∈ Set.Ioo c d := ⟨hr.1, lt_of_lt_of_le hr.2 (min_le_left _ _)⟩
      have hrcIcc : r ∈ Set.Icc c d := ⟨hrIoo.1.le, hrIoo.2.le⟩
      rw [hGdef]
      simp only
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (hspos r hrIoo)]
      have hnum := hf_le r hrcIcc
      have hsin : 5 / 6 * (sq * (r - c)) ≤ s r := by
        have hθ0 : 0 ≤ sq * (r - c) := by
          have : 0 < r - c := sub_pos.mpr hrc'
          positivity
        have hθ1 : sq * (r - c) ≤ 1 := by
          have h1 : r - c ≤ 1 / sq := by
            have h2 : r < c + 1 / sq := lt_of_lt_of_le hr.2 (min_le_right _ _)
            linarith
          calc sq * (r - c) ≤ sq * (1 / sq) := mul_le_mul_of_nonneg_left h1 hsq_pos.le
            _ = 1 := by field_simp
        have h := Real.sin_ge_sub_cube hθ0
        have hcube : (sq * (r - c)) ^ 3 / 6 ≤ (sq * (r - c)) / 6 := by
          have : (sq * (r - c)) ^ 3 ≤ sq * (r - c) := by
            have h2 : (sq * (r - c)) ^ 2 ≤ 1 := by nlinarith [hθ0, hθ1]
            nlinarith [hθ0, hθ1, h2]
          linarith
        rw [hsdef]
        simp only
        linarith
      have hsinpos : 0 < 5 / 6 * (sq * (r - c)) := by
        have : 0 < sq * (r - c) := mul_pos hsq_pos (sub_pos.mpr hrc')
        linarith
      rw [div_le_iff₀ (hspos r hrIoo)]
      have h1 : M * (r - c) ^ 2 ≤ (6 * M / (5 * sq)) * (r - c) * s r := by
        have h2 : (r - c) ≤ (6 / (5 * sq)) * s r := by
          have h3 : (5 / 6) * (sq * (r - c)) ≤ s r := hsin
          have := mul_le_mul_of_nonneg_left hsin (show 0 ≤ 6 / (5 * sq) by positivity)
          have heq : (6 / (5 * sq)) * (5 / 6 * (sq * (r - c))) = r - c := by
            field_simp
          linarith
        calc M * (r - c) ^ 2 = M * (r - c) * (r - c) := by ring
          _ ≤ M * (r - c) * ((6 / (5 * sq)) * s r) := by
              apply mul_le_mul_of_nonneg_left h2
              exact mul_nonneg hM (by linarith [hrc'])
          _ = (6 * M / (5 * sq)) * (r - c) * s r := by ring
      linarith [hnum, h1]
    have hlim : Tendsto (fun r : ℝ => (6 * M / (5 * sq)) * (r - c)) (𝓝[>] c) (𝓝 0) := by
      have h1 : Tendsto (fun r : ℝ => r - c) (𝓝[>] c) (𝓝 (c - c)) :=
        (tendsto_id.mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds
      simpa using h1.const_mul (6 * M / (5 * sq))
    exact squeeze_zero_norm' hbound hlim
  -- conclude
  have hIoo : ∀ r ∈ Set.Ioo c d, 0 ≤ f r := by
    intro r hr
    have hG0 : 0 ≤ G r := by
      have hle : ∀ᶠ r' in 𝓝[>] c, G r' ≤ G r := by
        rw [eventually_nhdsWithin_iff]
        filter_upwards [Ioo_mem_nhds (show c - 1 < c by linarith) hr.1] with r' hr' hcr'
        have hcr'' : c < r' := hcr'
        have hr'd : r' ∈ Set.Ioo c d := ⟨hcr'', lt_trans hr'.2 hr.2⟩
        exact hGmono hr'd hr (le_of_lt hr'.2)
      exact le_of_tendsto hGlim hle
    have hs := hspos r hr
    rw [hGdef] at hG0
    simp only at hG0
    exact (div_nonneg_iff.mp hG0).resolve_right (by intro h; linarith [h.2, hs]) |>.1
  intro r hr
  rcases eq_or_lt_of_le hr.1 with hrc | hrc
  · rw [← hrc, hfc]
  · rcases lt_or_eq_of_le hr.2 with hrd | hrd
    · exact hIoo r ⟨hrc, hrd⟩
    · -- right endpoint: use continuity from the left
      haveI : NeBot (𝓝[Set.Ico c d] d) := right_nhdsWithin_Ico_neBot hcd
      have ht : Tendsto f (𝓝[Set.Ico c d] d) (𝓝 (f d)) :=
        (hcont d ⟨hcd.le, le_rfl⟩).mono_left
          (nhdsWithin_mono d (fun x hx => ⟨hx.1, hx.2.le⟩))
      rw [hrd]
      refine ge_of_tendsto ht ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      rcases eq_or_lt_of_le hx.1 with hxc | hxc
      · rw [← hxc, hfc]
      · exact hIoo x ⟨hxc, hx.2⟩



set_option maxHeartbeats 790000 in
/-- **Sturm separation.**  A `C²` curve `X` with `|X''| ≤ L |X|` that is `≤ A` at the
endpoints `a`, `b` of an interval cannot reach `2A` at an interior point `c` unless
`b - a ≥ 2/√(2L)`. -/
theorem m4_sturm_sep {X V G : ℝ → Pos} {a b c A L : ℝ}
    (hL : 0 < L) (hA : 0 < A) (hab : a ≤ b) (hac : a ≤ c) (hcb : c ≤ b)
    (hX : ∀ r ∈ Set.Icc a b, HasDerivWithinAt X (V r) (Set.Icc a b) r)
    (hV : ∀ r ∈ Set.Icc a b, HasDerivWithinAt V (G r) (Set.Icc a b) r)
    (hG : ∀ r ∈ Set.Icc a b, ‖G r‖ ≤ L * ‖X r‖)
    (hlo1 : ‖X a‖ ≤ A) (hhi : 2 * A ≤ ‖X c‖) (hlo2 : ‖X b‖ ≤ A) :
    2 / Real.sqrt (2 * L) ≤ b - a := by
  have hXc : ContinuousOn X (Set.Icc a b) := fun r hr => (hX r hr).continuousWithinAt
  have hVc : ContinuousOn V (Set.Icc a b) := fun r hr => (hV r hr).continuousWithinAt
  obtain ⟨MX, hMX⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := fun p : ℝ => ‖X p‖) hXc.norm
  obtain ⟨MV, hMV⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := fun p : ℝ => ‖V p‖) hVc.norm
  have hMX0 : 0 ≤ MX := le_trans (norm_nonneg (X a)) (by simpa using hMX a ⟨le_rfl, hab⟩)
  have hMV0 : 0 ≤ MV := le_trans (norm_nonneg (V a)) (by simpa using hMV a ⟨le_rfl, hab⟩)
  -- `w = ‖X‖²` and its derivatives
  set w : ℝ → ℝ := fun r => ⟪X r, X r⟫_ℝ with hwdef
  set w1 : ℝ → ℝ := fun r => 2 * ⟪X r, V r⟫_ℝ with hw1def
  set w2 : ℝ → ℝ := fun r => 2 * ⟪G r, X r⟫_ℝ + 2 * ‖V r‖ ^ 2 with hw2def
  have hw : ∀ r ∈ Set.Icc a b, HasDerivWithinAt w (w1 r) (Set.Icc a b) r := by
    intro r hr
    have h := (hX r hr).inner ℝ (hX r hr)
    have hcomm : ⟪V r, X r⟫_ℝ = ⟪X r, V r⟫_ℝ := (real_inner_comm (V r) (X r)).symm
    have heq : ⟪X r, V r⟫_ℝ + ⟪V r, X r⟫_ℝ = w1 r := by
      rw [hw1def, hcomm]; ring
    exact heq ▸ h
  have hw1 : ∀ r ∈ Set.Icc a b, HasDerivWithinAt w1 (w2 r) (Set.Icc a b) r := by
    intro r hr
    have h := (hX r hr).inner ℝ (hV r hr)
    have heq : ⟪X r, G r⟫_ℝ + ⟪V r, V r⟫_ℝ = ⟪X r, G r⟫_ℝ + ‖V r‖ ^ 2 := by
      rw [real_inner_self_eq_norm_sq]
    have hcomm : ⟪X r, G r⟫_ℝ = ⟪G r, X r⟫_ℝ := (real_inner_comm (X r) (G r)).symm
    have heq2 : 2 * (⟪X r, G r⟫_ℝ + ⟪V r, V r⟫_ℝ) = w2 r := by
      rw [hw2def, real_inner_self_eq_norm_sq (V r), hcomm]; ring
    have h2 := h.const_mul 2
    exact heq2 ▸ h2
  have hw2 : ∀ r ∈ Set.Icc a b, -(2 * L) * w r ≤ w2 r := by
    intro r hr
    have h1 : |⟪G r, X r⟫_ℝ| ≤ ‖G r‖ * ‖X r‖ := abs_real_inner_le_norm (G r) (X r)
    have h2 : ‖G r‖ * ‖X r‖ ≤ L * ‖X r‖ ^ 2 := by
      have := hG r hr
      have hx0 : 0 ≤ ‖X r‖ := norm_nonneg _
      nlinarith
    have h3 : ⟪G r, X r⟫_ℝ ≥ -(L * ‖X r‖ ^ 2) := by
      have := abs_le.mp h1
      linarith [h1, h2]
    have hw_eq : w r = ‖X r‖ ^ 2 := real_inner_self_eq_norm_sq (X r)
    rw [hw2def, hw_eq]
    nlinarith [h3, sq_nonneg ‖V r‖]
  have hw_cont : ContinuousOn w (Set.Icc a b) := fun r hr => (hw r hr).continuousWithinAt
  have hw1_cont : ContinuousOn w1 (Set.Icc a b) := fun r hr => (hw1 r hr).continuousWithinAt
  -- a maximum point of `w` in `[a,b]`
  obtain ⟨cstar, hcs_mem, hcs_max⟩ :=
    isCompact_Icc.exists_isMaxOn (s := Set.Icc a b) ⟨a, le_rfl, hab⟩ hw_cont
  have hcs_sq : w cstar = ‖X cstar‖ ^ 2 := real_inner_self_eq_norm_sq (X cstar)
  have hcs_ge : 4 * A ^ 2 ≤ w cstar := by
    have h1 : w c ≤ w cstar := hcs_max ⟨hac, hcb⟩
    have h2 : w c = ‖X c‖ ^ 2 := real_inner_self_eq_norm_sq (X c)
    nlinarith [h1, h2, hhi, hA]
  have hwa_le : w a ≤ A ^ 2 := by
    have h : w a = ‖X a‖ ^ 2 := real_inner_self_eq_norm_sq (X a)
    nlinarith [h, hlo1, hA, norm_nonneg (X a)]
  have hwb_le : w b ≤ A ^ 2 := by
    have h : w b = ‖X b‖ ^ 2 := real_inner_self_eq_norm_sq (X b)
    nlinarith [h, hlo2, hA, norm_nonneg (X b)]
  have hcs_a : a < cstar := by
    rcases eq_or_lt_of_le hcs_mem.1 with h | h
    · exfalso; rw [← h] at hcs_ge; nlinarith [hwa_le, hA]
    · exact h
  have hcs_b : cstar < b := by
    rcases eq_or_lt_of_le hcs_mem.2 with h | h
    · exfalso; rw [h] at hcs_ge; nlinarith [hwb_le, hA]
    · exact h
  have hw1_zero : w1 cstar = 0 := by
    have hloc : IsLocalMax w cstar := hcs_max.isLocalMax (Icc_mem_nhds hcs_a hcs_b)
    have hder : HasDerivAt w (w1 cstar) cstar :=
      (hw cstar hcs_mem).hasDerivAt (Icc_mem_nhds hcs_a hcs_b)
    exact hloc.hasDerivAt_eq_zero hder
  -- the comparison function
  set q : ℝ := 2 * L with hqdef
  have hq : 0 < q := by positivity
  set sq : ℝ := Real.sqrt q with hsqdef
  have hsq_pos : 0 < sq := Real.sqrt_pos.mpr hq
  have hsq_sq : sq ^ 2 = q := Real.sq_sqrt hq.le
  set f : ℝ → ℝ := fun r => w r - w cstar * Real.cos (sq * (r - cstar)) with hfdef
  set f1 : ℝ → ℝ := fun r => w1 r + w cstar * sq * Real.sin (sq * (r - cstar)) with hf1def
  set f2 : ℝ → ℝ := fun r => w2 r + q * w cstar * Real.cos (sq * (r - cstar)) with hf2def
  have hsinderiv : ∀ r : ℝ, HasDerivAt (fun r : ℝ => Real.cos (sq * (r - cstar)))
      (-Real.sin (sq * (r - cstar)) * sq) r := by
    intro r
    have hlin : HasDerivAt (fun r : ℝ => sq * (r - cstar)) sq r := by
      have h := ((hasDerivAt_id r).sub_const cstar).const_mul sq
      simpa using h
    exact (Real.hasDerivAt_cos (sq * (r - cstar))).comp r hlin
  have hcos_sin : ∀ r : ℝ, HasDerivAt (fun r : ℝ => Real.cos (sq * (r - cstar)))
      (-Real.sin (sq * (r - cstar)) * sq) r := by
    intro r
    have hlin : HasDerivAt (fun r : ℝ => sq * (r - cstar)) sq r := by
      have h := ((hasDerivAt_id r).sub_const cstar).const_mul sq
      simpa using h
    exact (Real.hasDerivAt_cos (sq * (r - cstar))).comp r hlin
  have hf_dw : ∀ r ∈ Set.Icc a b, HasDerivWithinAt f (f1 r) (Set.Icc a b) r := by
    intro r hr
    have h1 := hw r hr
    have h2 : HasDerivWithinAt (fun r : ℝ => w cstar * Real.cos (sq * (r - cstar)))
        (w cstar * (-Real.sin (sq * (r - cstar)) * sq)) (Set.Icc a b) r :=
      ((hcos_sin r).const_mul (w cstar)).hasDerivWithinAt
    have h := h1.sub h2
    have heq : w1 r - w cstar * (-Real.sin (sq * (r - cstar)) * sq) = f1 r := by
      rw [hf1def]; ring
    exact heq ▸ h
  have hf1_dw : ∀ r ∈ Set.Icc a b, HasDerivWithinAt f1 (f2 r) (Set.Icc a b) r := by
    intro r hr
    have h1 := hw1 r hr
    have hlin : ∀ r : ℝ, HasDerivAt (fun r : ℝ => sq * (r - cstar)) sq r := by
      intro r
      have h := ((hasDerivAt_id r).sub_const cstar).const_mul sq
      simpa using h
    have hsin : HasDerivWithinAt (fun r : ℝ => Real.sin (sq * (r - cstar)))
        (Real.cos (sq * (r - cstar)) * sq) (Set.Icc a b) r :=
      ((hlin r).sin).hasDerivWithinAt
    have h2 := hsin.const_mul (w cstar * sq)
    have h := h1.add h2
    have heq : w2 r + w cstar * sq * (Real.cos (sq * (r - cstar)) * sq) = f2 r := by
      rw [hf2def, hqdef]
      have hq2 : sq * sq = 2 * L := by
        calc sq * sq = sq ^ 2 := by ring
          _ = q := hsq_sq
          _ = 2 * L := hqdef
      have : w cstar * sq * (Real.cos (sq * (r - cstar)) * sq) =
          2 * L * w cstar * Real.cos (sq * (r - cstar)) := by
        have := hq2
        calc w cstar * sq * (Real.cos (sq * (r - cstar)) * sq)
            = w cstar * (sq * sq) * Real.cos (sq * (r - cstar)) := by ring
          _ = w cstar * (2 * L) * Real.cos (sq * (r - cstar)) := by rw [hq2]
          _ = 2 * L * w cstar * Real.cos (sq * (r - cstar)) := by ring
      rw [this]
    exact heq ▸ h
  have hf_ineq : ∀ r ∈ Set.Ioo a b, -q * f r ≤ f2 r := by
    intro r hr
    have h := hw2 r ⟨hr.1.le, hr.2.le⟩
    rw [hfdef, hf2def, hqdef]
    nlinarith [h]
  have hf_c : f cstar = 0 := by
    rw [hfdef]; simp
  have hf1_c : f1 cstar = 0 := by
    rw [hf1def]; simp [hw1_zero]
  -- a posteriori bound on `f2`
  set M2 : ℝ := 2 * L * MX ^ 2 + 2 * MV ^ 2 + q * MX ^ 2 with hM2def
  have hM2_nonneg : 0 ≤ M2 := by positivity
  have hf2_bdd : ∀ r ∈ Set.Icc a b, |f2 r| ≤ M2 := by
    intro r hr
    have hxr : ‖X r‖ ≤ MX := by simpa using hMX r hr
    have hvr : ‖V r‖ ≤ MV := by simpa using hMV r hr
    have hgr : ‖G r‖ ≤ L * MX := le_trans (hG r hr) (by nlinarith [hxr, hMX0, hL])
    have h1 : |w2 r| ≤ 2 * L * MX ^ 2 + 2 * MV ^ 2 := by
      rw [hw2def]
      have ha : |⟪G r, X r⟫_ℝ| ≤ L * MX ^ 2 := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        nlinarith [hgr, hxr, hL, hMX0, norm_nonneg (G r), norm_nonneg (X r)]
      calc |2 * ⟪G r, X r⟫_ℝ + 2 * ‖V r‖ ^ 2| ≤ |2 * ⟪G r, X r⟫_ℝ| + |2 * ‖V r‖ ^ 2| := abs_add_le _ _
        _ = 2 * |⟪G r, X r⟫_ℝ| + 2 * ‖V r‖ ^ 2 := by
            simp only [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
              abs_of_nonneg (sq_nonneg ‖V r‖)]
        _ ≤ 2 * (L * MX ^ 2) + 2 * MV ^ 2 := by
            have : ‖V r‖ ^ 2 ≤ MV ^ 2 := by nlinarith [hvr, hMV0, norm_nonneg (V r)]
            linarith [ha]
        _ = 2 * L * MX ^ 2 + 2 * MV ^ 2 := by ring
    have hwcs0 : 0 ≤ w cstar := by rw [hcs_sq]; positivity
    have h2 : |q * w cstar * Real.cos (sq * (r - cstar))| ≤ q * MX ^ 2 := by
      have hcos1 : |Real.cos (sq * (r - cstar))| ≤ 1 := Real.abs_cos_le_one _
      have hwle : w cstar ≤ MX ^ 2 := by
        have hx1 : ‖X cstar‖ ≤ MX := by simpa using hMX cstar hcs_mem
        rw [hcs_sq]; nlinarith [hx1, hMX0, norm_nonneg (X cstar)]
      rw [abs_mul, abs_mul, abs_of_pos hq, abs_of_nonneg hwcs0]
      calc q * w cstar * |Real.cos (sq * (r - cstar))| ≤ q * w cstar * 1 := by
            apply mul_le_mul_of_nonneg_left hcos1 (by positivity)
        _ = q * w cstar := by ring
        _ ≤ q * MX ^ 2 := by nlinarith [hwle, hq]
    rw [hf2def]
    calc |w2 r + q * w cstar * Real.cos (sq * (r - cstar))|
        ≤ |w2 r| + |q * w cstar * Real.cos (sq * (r - cstar))| := abs_add_le _ _
      _ ≤ (2 * L * MX ^ 2 + 2 * MV ^ 2) + q * MX ^ 2 := add_le_add h1 h2
      _ = M2 := by rw [hM2def]
  -- comparison to the right of `cstar`
  set hop : ℝ := 1 / sq with hopdef
  have hop_pos : 0 < hop := by positivity
  have hpi_ge : (1 : ℝ) ≤ Real.pi := by
    have h := Real.pi_pos
    linarith [Real.two_le_pi]
  have hright : ∀ r ∈ Set.Icc cstar (min b (cstar + hop)), 0 ≤ f r := by
    have hcsd : cstar < min b (cstar + hop) := lt_min hcs_b (by linarith)
    have hsub : Set.Icc cstar (min b (cstar + hop)) ⊆ Set.Icc a b :=
      fun x hx => ⟨le_trans hcs_a.le hx.1, le_trans hx.2 (min_le_left _ _)⟩
    refine m4_cmp_nonneg (f := f) (f1 := f1) (f2 := f2) (M := M2) hq hcsd ?_ ?_ ?_ ?_ ?_ hM2_nonneg hf_c hf1_c
    · -- `d ≤ cstar + π / √q`
      have hd1 : min b (cstar + hop) ≤ cstar + 1 / sq := by
        have : min b (cstar + hop) ≤ cstar + hop := min_le_right _ _
        simpa [hopdef] using this
      have hd2 : cstar + 1 / sq ≤ cstar + Real.pi / sq := by
        have : 1 / sq ≤ Real.pi / sq :=
          div_le_div_of_nonneg_right hpi_ge hsq_pos.le
        linarith
      have hpi : Real.pi / Real.sqrt q = Real.pi / sq := rfl
      rw [hpi]; linarith
    · intro r hr
      exact (hf_dw r (hsub hr)).mono hsub
    · intro r hr
      exact (hf1_dw r (hsub hr)).mono hsub
    · intro r hr
      have h2 : r < b := by
        have h1 : min b (cstar + hop) ≤ b := min_le_left _ _
        linarith [hr.2]
      exact hf_ineq r ⟨hcs_a.trans hr.1, h2⟩
    · intro r hr
      exact hf2_bdd r (hsub hr)
  -- comparison to the left of `cstar` via reflection
  have hleft : ∀ r ∈ Set.Icc (cstar - min (cstar - a) hop) cstar, 0 ≤ f r := by
    set dd : ℝ := cstar + min (cstar - a) hop with hdddef
    have hma : 0 < cstar - a := by linarith
    have hmh : 0 < min (cstar - a) hop := lt_min hma hop_pos
    have hcsd : cstar < dd := by linarith
    -- reflected functions
    set gr : ℝ → ℝ := fun t => f (2 * cstar - t) with hgrdef
    set gr1 : ℝ → ℝ := fun t => -f1 (2 * cstar - t) with hgr1def
    set gr2 : ℝ → ℝ := fun t => f2 (2 * cstar - t) with hgr2def
    have hgr_dw : ∀ r ∈ Set.Icc cstar dd, HasDerivWithinAt gr (gr1 r) (Set.Icc cstar dd) r := by
      intro r hr
      have hr' : 2 * cstar - r ∈ Set.Icc a b := by
        refine ⟨?_, ?_⟩
        · have := hr.2
          have h1 : min (cstar - a) hop ≤ cstar - a := min_le_left _ _
          linarith
        · have := hr.1
          linarith
      have hlin : HasDerivWithinAt (fun t : ℝ => 2 * cstar - t) (-1) (Set.Icc cstar dd) r := by
        have h1 : HasDerivWithinAt (fun t : ℝ => t) 1 (Set.Icc cstar dd) r :=
          hasDerivWithinAt_id r _
        have h := (hasDerivWithinAt_const (𝕜 := ℝ) r (Set.Icc cstar dd) (2 * cstar)).sub h1
        have heq : (0 : ℝ) - 1 = -1 := by norm_num
        rw [heq] at h
        exact h
      have hcomp := (hf_dw (2 * cstar - r) hr').comp r hlin (by
        intro t ht
        show 2 * cstar - t ∈ Set.Icc a b
        have h1 : min (cstar - a) hop ≤ cstar - a := min_le_left _ _
        have h2 : t ≤ cstar + min (cstar - a) hop := ht.2
        have h3 : cstar ≤ t := ht.1
        refine ⟨?_, ?_⟩ <;> linarith)
      have heq : f1 (2 * cstar - r) * (-1) = gr1 r := by rw [hgr1def]; ring
      exact heq ▸ hcomp
    have hgr1_dw : ∀ r ∈ Set.Icc cstar dd, HasDerivWithinAt gr1 (gr2 r) (Set.Icc cstar dd) r := by
      intro r hr
      have hr' : 2 * cstar - r ∈ Set.Icc a b := by
        refine ⟨?_, ?_⟩
        · have h1 : min (cstar - a) hop ≤ cstar - a := min_le_left _ _
          have := hr.2; linarith
        · have := hr.1; linarith
      have hlin : HasDerivWithinAt (fun t : ℝ => 2 * cstar - t) (-1) (Set.Icc cstar dd) r := by
        have h1 : HasDerivWithinAt (fun t : ℝ => t) 1 (Set.Icc cstar dd) r :=
          hasDerivWithinAt_id r _
        have h := (hasDerivWithinAt_const (𝕜 := ℝ) r (Set.Icc cstar dd) (2 * cstar)).sub h1
        have heq : (0 : ℝ) - 1 = -1 := by norm_num
        rw [heq] at h
        exact h
      have hcomp : HasDerivWithinAt (fun t => f1 (2 * cstar - t))
          (f2 (2 * cstar - r) * (-1)) (Set.Icc cstar dd) r :=
        (hf1_dw (2 * cstar - r) hr').comp r hlin (by
          intro t ht
          show 2 * cstar - t ∈ Set.Icc a b
          have h1 : min (cstar - a) hop ≤ cstar - a := min_le_left _ _
          have h2 : t ≤ cstar + min (cstar - a) hop := ht.2
          have h3 : cstar ≤ t := ht.1
          refine ⟨?_, ?_⟩ <;> linarith)
      have hneg := hcomp.neg
      have heq : -(f2 (2 * cstar - r) * (-1)) = gr2 r := by rw [hgr2def]; ring
      rw [heq] at hneg
      exact hneg
    have hgr_ineq : ∀ r ∈ Set.Ioo cstar dd, -q * gr r ≤ gr2 r := by
      intro r hr
      have hr' : 2 * cstar - r ∈ Set.Ioo a b := by
        refine ⟨?_, ?_⟩
        · have h1 : min (cstar - a) hop ≤ cstar - a := min_le_left _ _
          have := hr.2; linarith
        · have := hr.1; linarith
      rw [hgrdef, hgr2def]
      exact hf_ineq (2 * cstar - r) hr'
    have hgr2_bdd : ∀ r ∈ Set.Icc cstar dd, |gr2 r| ≤ M2 := by
      intro r hr
      rw [hgr2def]
      apply hf2_bdd
      refine ⟨?_, ?_⟩
      · have h1 : min (cstar - a) hop ≤ cstar - a := min_le_left _ _
        have := hr.2; linarith
      · have := hr.1; linarith
    have hgrc : gr cstar = 0 := by
      have h2 : 2 * cstar - cstar = cstar := by ring
      rw [hgrdef]; simp only [h2]; exact hf_c
    have hgr1c : gr1 cstar = 0 := by
      have h2 : 2 * cstar - cstar = cstar := by ring
      rw [hgr1def]; simp only [h2, hf1_c, neg_zero]
    have hd_le : dd ≤ cstar + Real.pi / Real.sqrt q := by
      have hd1 : dd ≤ cstar + 1 / sq := by
        have : min (cstar - a) hop ≤ hop := min_le_right _ _
        have : dd = cstar + min (cstar - a) hop := hdddef
        rw [this, hopdef] at *; linarith [this]
      have hd2 : cstar + 1 / sq ≤ cstar + Real.pi / sq := by
        have : 1 / sq ≤ Real.pi / sq := div_le_div_of_nonneg_right hpi_ge hsq_pos.le
        linarith
      have hpi : Real.pi / Real.sqrt q = Real.pi / sq := rfl
      rw [hpi]; linarith
    have hres := m4_cmp_nonneg (f := gr) (f1 := gr1) (f2 := gr2) (M := M2) hq hcsd hd_le
      hgr_dw hgr1_dw hgr_ineq hgr2_bdd hM2_nonneg hgrc hgr1c
    intro r hr
    have hmem : 2 * cstar - r ∈ Set.Icc cstar dd := by
      refine ⟨?_, ?_⟩
      · have := hr.2; linarith
      · have h1 : min (cstar - a) hop ≤ cstar - a := min_le_left _ _
        have := hr.1; linarith
    have h2 : 0 ≤ f (2 * cstar - (2 * cstar - r)) := by
      simpa [hgrdef] using hres (2 * cstar - r) hmem
    rwa [show 2 * cstar - (2 * cstar - r) = r by ring] at h2
  -- conclude
  have hb_gt : hop < b - cstar := by
    rcases lt_or_ge hop (b - cstar) with hgt | hle
    · exact hgt
    · exfalso
      -- then `min b (cstar + hop) = b`
      have hmin : min b (cstar + hop) = b := min_eq_left (by linarith)
      have hfb : 0 ≤ f b := hright b ⟨hcs_b.le, by rw [hmin]⟩
      rw [hfdef] at hfb
      -- cos bound
      have hθ0 : 0 ≤ sq * (b - cstar) := by
        have : 0 ≤ b - cstar := by linarith
        positivity
      have hθ1 : sq * (b - cstar) ≤ 1 := by
        calc sq * (b - cstar) = (b - cstar) / hop := by
              rw [hopdef]; field_simp
          _ ≤ 1 := by
              rw [div_le_one hop_pos]; exact hle
      have hcos : 1 / 2 ≤ Real.cos (sq * (b - cstar)) := by
        have h1 := Real.one_sub_sq_div_two_le_cos (x := sq * (b - cstar))
        have h2 : (sq * (b - cstar)) ^ 2 ≤ 1 := by nlinarith only [hθ0, hθ1]
        linarith only [h1, h2]
      have hwb : w cstar ≤ 2 * w b := by nlinarith only [hfb, hcos, hcs_ge]
      nlinarith only [hwb, hcs_ge, hwb_le, hA]
  have ha_gt : hop < cstar - a := by
    rcases lt_or_ge hop (cstar - a) with hgt | hle
    · exact hgt
    · exfalso
      have hmin : min (cstar - a) hop = cstar - a := min_eq_left hle
      have hfa : 0 ≤ f a := hleft a ⟨by rw [hmin]; linarith [hcs_a], hcs_a.le⟩
      rw [hfdef] at hfa
      simp only at hfa
      -- use evenness: cos(sq*(a-cstar)) = cos(sq*(cstar-a))
      have hcos_eq : Real.cos (sq * (a - cstar)) = Real.cos (sq * (cstar - a)) := by
        have : sq * (a - cstar) = -(sq * (cstar - a)) := by ring
        rw [this, Real.cos_neg]
      rw [hcos_eq] at hfa
      have hθ : sq * (cstar - a) ≤ 1 := by
        calc sq * (cstar - a) = (cstar - a) / hop := by rw [hopdef]; field_simp
          _ ≤ 1 := by rw [div_le_one hop_pos]; exact hle
      have hθnn : 0 ≤ sq * (cstar - a) := by
        have : 0 ≤ cstar - a := by linarith
        positivity
      have hcos : 1 / 2 ≤ Real.cos (sq * (cstar - a)) := by
        have h1 := Real.one_sub_sq_div_two_le_cos (x := sq * (cstar - a))
        have h2 : (sq * (cstar - a)) ^ 2 ≤ 1 := by nlinarith only [hθnn, hθ]
        linarith only [h1, h2]
      have hwa : w cstar ≤ 2 * w a := by nlinarith only [hfa, hcos, hcs_ge]
      nlinarith only [hwa, hcs_ge, hwa_le, hA]
  -- sum up
  have h2L : Real.sqrt (2 * L) = sq := by rw [hsqdef, hqdef]
  have hgoal : (2 : ℝ) / Real.sqrt (2 * L) = 2 * (1 / sq) := by
    rw [h2L]; ring
  rw [hgoal]
  linarith

end RieszChaos.ProofsB.M6
