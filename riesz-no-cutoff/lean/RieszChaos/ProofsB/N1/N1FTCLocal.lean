module

public import RieszChaos.ProofsB.N1.N1Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval

namespace RieszChaos.N1

open RieszChaos

/-- Local moving weighted interval derivative: it suffices that `g` is
continuous on `[r-|L|-1, r+|L|+1]`. -/
lemma hasDerivAt_weighted_interval_on {L r : ℝ} (hL : L ≠ 0) {g : ℝ → Pos}
    (hcont : ContinuousOn g (Set.Icc (r - |L| - 1) (r + |L| + 1))) :
    HasDerivAt (fun x : ℝ => ∫ v in x..(x + L), (1 - (v - x) / L) • g v)
      (-g r + L⁻¹ • ∫ v in r..(r + L), g v) r := by
  let B : Set ℝ := Set.Icc (r - |L| - 1) (r + |L| + 1)
  have hLabs : 0 ≤ |L| := abs_nonneg L
  have hLlow : -|L| ≤ L := neg_abs_le L
  have hLup : L ≤ |L| := le_abs_self L
  have hB_r : r ∈ B := by
    simp only [B, Set.mem_Icc]
    constructor <;> linarith
  have hB_rL : r + L ∈ B := by
    simp only [B, Set.mem_Icc]
    constructor <;> linarith
  have hint_of_cont : ∀ {u : ℝ → Pos}, ContinuousOn u B →
      ∀ {a b : ℝ}, a ∈ B → b ∈ B → IntervalIntegrable u volume a b := by
    intro u hu a b ha hb
    apply ContinuousOn.intervalIntegrable
    apply hu.mono
    intro y hy
    rcases le_total a b with hab | hba
    · rw [Set.uIcc_of_le hab] at hy
      exact ⟨by linarith [ha.1, hy.1], by linarith [hb.2, hy.2]⟩
    · rw [Set.uIcc_of_ge hba] at hy
      exact ⟨by linarith [hb.1, hy.1], by linarith [ha.2, hy.2]⟩
  have hint_g : ∀ {a b : ℝ}, a ∈ B → b ∈ B → IntervalIntegrable g volume a b :=
    fun ha hb => hint_of_cont hcont ha hb
  have hcont_vg : ContinuousOn (fun v : ℝ => v • g v) B :=
    continuousOn_id.smul hcont
  have hint_vg : ∀ {a b : ℝ}, a ∈ B → b ∈ B →
      IntervalIntegrable (fun v : ℝ => v • g v) volume a b :=
    fun ha hb => hint_of_cont hcont_vg ha hb
  have hcont_r : ContinuousAt g r :=
    hcont.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have hcont_rL : ContinuousAt g (r + L) :=
    hcont.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have hU_r : r ∈ Set.Ioo (r - |L| - 1) (r + |L| + 1) := by
    constructor <;> linarith
  have hU_rL : r + L ∈ Set.Ioo (r - |L| - 1) (r + |L| + 1) := by
    constructor <;> linarith
  have hcontU : ContinuousOn g (Set.Ioo (r - |L| - 1) (r + |L| + 1)) :=
    hcont.mono Set.Ioo_subset_Icc_self
  have hcontVgU : ContinuousOn (fun v : ℝ => v • g v)
      (Set.Ioo (r - |L| - 1) (r + |L| + 1)) :=
    hcont_vg.mono Set.Ioo_subset_Icc_self
  have hmeas_r : StronglyMeasurableAtFilter g (𝓝 r) volume :=
    hcontU.stronglyMeasurableAtFilter isOpen_Ioo r hU_r
  have hmeas_rL : StronglyMeasurableAtFilter g (𝓝 (r + L)) volume :=
    hcontU.stronglyMeasurableAtFilter isOpen_Ioo (r + L) hU_rL
  have hmeas_vg_r : StronglyMeasurableAtFilter (fun v : ℝ => v • g v) (𝓝 r) volume :=
    hcontVgU.stronglyMeasurableAtFilter isOpen_Ioo r hU_r
  have hmeas_vg_rL : StronglyMeasurableAtFilter (fun v : ℝ => v • g v) (𝓝 (r + L)) volume :=
    hcontVgU.stronglyMeasurableAtFilter isOpen_Ioo (r + L) hU_rL
  let I0 : ℝ → Pos := fun x => ∫ v in x..(x + L), g v
  let I1 : ℝ → Pos := fun x => ∫ v in x..(x + L), v • g v
  have hsmall : ∀ᶠ x : ℝ in 𝓝 r, x ∈ B ∧ x + L ∈ B := by
    have hioo : ∀ᶠ x : ℝ in 𝓝 r, x ∈ Set.Ioo (r - 1) (r + 1) :=
      Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [hioo] with x hx
    constructor
    · simp only [B, Set.mem_Icc]
      constructor <;> linarith [hx.1, hx.2, hLabs]
    · simp only [B, Set.mem_Icc]
      constructor <;> linarith [hx.1, hx.2, hLlow, hLup]
  have hI0 : HasDerivAt I0 (g (r + L) - g r) r := by
    let J : ℝ → Pos := fun y => ∫ v in r..y, g v
    have hJ_rL : HasDerivAt J (g (r + L)) (r + L) :=
      intervalIntegral.integral_hasDerivAt_right (hint_g hB_r hB_rL) hmeas_rL hcont_rL
    have hJ_r : HasDerivAt J (g r) r :=
      intervalIntegral.integral_hasDerivAt_right (hint_g hB_r hB_r) hmeas_r hcont_r
    have hshift : HasDerivAt (fun x : ℝ => x + L) 1 r := by
      simpa using (hasDerivAt_id (x := r)).add_const L
    have h1 : HasDerivAt (fun x : ℝ => J (x + L)) (g (r + L)) r := by
      have hc := HasDerivAt.scomp r hJ_rL hshift
      change HasDerivAt (fun x : ℝ => J (x + L)) (g (r + L)) r
      convert hc using 1
      · ext x; rfl
      · simp
    have heq : I0 =ᶠ[𝓝 r] fun x : ℝ => J (x + L) - J x := by
      filter_upwards [hsmall] with x hx
      have hxL : IntervalIntegrable g volume r x := hint_g hB_r hx.1
      have hx2 : IntervalIntegrable g volume x (x + L) := hint_g hx.1 hx.2
      have hsplit := intervalIntegral.integral_add_adjacent_intervals hxL hx2
      have hsum : (∫ v in r..(x + L), g v) = (∫ v in r..x, g v) + (∫ v in x..(x + L), g v) := by
        rw [← hsplit]
      show (∫ v in x..(x + L), g v) = (∫ v in r..(x + L), g v) - (∫ v in r..x, g v)
      rw [hsum]; abel
    exact (h1.sub hJ_r).congr_of_eventuallyEq heq
  have hI1 : HasDerivAt I1 ((r + L) • g (r + L) - r • g r) r := by
    let h : ℝ → Pos := fun v => v • g v
    let J : ℝ → Pos := fun y => ∫ v in r..y, h v
    have hcont_h_r : ContinuousAt h r := continuousAt_id.smul hcont_r
    have hcont_h_rL : ContinuousAt h (r + L) := continuousAt_id.smul hcont_rL
    have hJ_rL : HasDerivAt J (h (r + L)) (r + L) :=
      intervalIntegral.integral_hasDerivAt_right (hint_vg hB_r hB_rL) hmeas_vg_rL hcont_h_rL
    have hJ_r : HasDerivAt J (h r) r :=
      intervalIntegral.integral_hasDerivAt_right (hint_vg hB_r hB_r) hmeas_vg_r hcont_h_r
    have hshift : HasDerivAt (fun x : ℝ => x + L) 1 r := by
      simpa using (hasDerivAt_id (x := r)).add_const L
    have h1 : HasDerivAt (fun x : ℝ => J (x + L)) (h (r + L)) r := by
      have hc := HasDerivAt.scomp r hJ_rL hshift
      change HasDerivAt (fun x : ℝ => J (x + L)) (h (r + L)) r
      convert hc using 1
      · ext x; rfl
      · simp
    have heq : I1 =ᶠ[𝓝 r] fun x : ℝ => J (x + L) - J x := by
      filter_upwards [hsmall] with x hx
      have hxL : IntervalIntegrable h volume r x := hint_vg hB_r hx.1
      have hx2 : IntervalIntegrable h volume x (x + L) := hint_vg hx.1 hx.2
      have hsplit := intervalIntegral.integral_add_adjacent_intervals hxL hx2
      have hsum : (∫ v in r..(x + L), h v) = (∫ v in r..x, h v) + (∫ v in x..(x + L), h v) := by
        rw [← hsplit]
      show (∫ v in x..(x + L), h v) = (∫ v in r..(x + L), h v) - (∫ v in r..x, h v)
      rw [hsum]; abel
    exact (h1.sub hJ_r).congr_of_eventuallyEq heq
  have heq : (fun x : ℝ => ∫ v in x..(x + L), (1 - (v - x) / L) • g v)
      =ᶠ[𝓝 r] fun x : ℝ => (1 + x / L) • I0 x - L⁻¹ • I1 x := by
    filter_upwards [hsmall] with x hx
    have hc0 : ContinuousOn (fun v : ℝ => (1 + x / L) • g v) B :=
      hcont.const_smul (1 + x / L)
    have hc1 : ContinuousOn (fun v : ℝ => L⁻¹ • (v • g v)) B :=
      hcont_vg.const_smul L⁻¹
    have h0 : IntervalIntegrable (fun v : ℝ => (1 + x / L) • g v) volume x (x + L) :=
      hint_of_cont hc0 hx.1 hx.2
    have h1 : IntervalIntegrable (fun v : ℝ => L⁻¹ • (v • g v)) volume x (x + L) :=
      hint_of_cont hc1 hx.1 hx.2
    calc
      (∫ v in x..(x + L), (1 - (v - x) / L) • g v)
          = ∫ v in x..(x + L), ((1 + x / L) • g v - L⁻¹ • (v • g v)) := by
              apply intervalIntegral.integral_congr
              intro v hv
              show (1 - (v - x) / L) • g v = (1 + x / L) • g v - L⁻¹ • (v • g v)
              have hv' : (1 - (v - x) / L) = (1 + x / L) - L⁻¹ * v := by
                field_simp; ring
              rw [hv', sub_smul, smul_smul]
      _ = (∫ v in x..(x + L), (1 + x / L) • g v) -
            ∫ v in x..(x + L), L⁻¹ • (v • g v) :=
            intervalIntegral.integral_sub h0 h1
      _ = (1 + x / L) • (∫ v in x..(x + L), g v) -
            L⁻¹ • ∫ v in x..(x + L), v • g v := by
            rw [intervalIntegral.integral_smul, intervalIntegral.integral_smul]
  have hcoef : HasDerivAt (fun x : ℝ => 1 + x / L) L⁻¹ r := by
    have h : HasDerivAt (fun x : ℝ => x / L) L⁻¹ r := by
      simpa using (hasDerivAt_id (x := r)).div_const L
    exact h.const_add 1
  have hlin := (hcoef.smul hI0).sub (hI1.const_smul L⁻¹)
  have hval : (L⁻¹ • I0 r + (1 + r / L) • (g (r + L) - g r) -
      L⁻¹ • ((r + L) • g (r + L) - r • g r)) = -g r + L⁻¹ • I0 r := by
    have e3 : (1 + r / L) = (r + L) / L := by field_simp; ring
    have e1 : L⁻¹ * (r + L) = (r + L) / L := by field_simp
    have e2 : L⁻¹ * r = r / L := by field_simp
    have e4 : (r + L) / L = r / L + 1 := by field_simp
    simp only [smul_sub, smul_smul]
    rw [e3, e1, e2, e4]
    module
  have hlin' : HasDerivAt (fun x : ℝ => (1 + x / L) • I0 x - L⁻¹ • I1 x)
      (-g r + L⁻¹ • I0 r) r := by
    have hD : (1 + r / L) • (g (r + L) - g r) + L⁻¹ • I0 r -
        L⁻¹ • ((r + L) • g (r + L) - r • g r) = -g r + L⁻¹ • I0 r := by
      rw [add_comm]
      exact hval
    rw [← hD]
    exact hlin
  exact hlin'.congr_of_eventuallyEq heq

/-- Fundamental theorem of calculus along the independent Vlasov flow for the
impulse `A` of TeX 1051: `D_0 A = U - R_{ik}`. -/
theorem D0P_impulseA_eq_on {N : ℕ} {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {R : ℝ → Phase → Phase → Pos} {L : ℝ} (hL : 0 < L)
    {i k : Fin N} {s : ℝ} {Z : Config N}
    (hs : s ∈ Set.Ioo (0 : ℝ) (T + 1 - L))
    (hcont : ContinuousOn (fun v : ℝ =>
      R v (Φ v s (Z i)) (Φ v s (Z k))) (Set.Icc (s - L - 1) (s + L + 1))) :
    D0P Φ (fun t' W => impulseA Φ R L i k t' W) s Z =
      impulseU Φ R L i k s Z - retainedR R i k s Z := by
  let g : ℝ → Pos := fun v => R v (Φ v s (Z i)) (Φ v s (Z k))
  let F : ℝ → Pos := fun x => ∫ v in x..(x + L), (1 - (v - x) / L) • g v
  have hF : HasDerivAt F (-g s + L⁻¹ • ∫ v in s..(s + L), g v) s :=
    hasDerivAt_weighted_interval_on hL.ne' (by simpa [g, abs_of_pos hL] using hcont)
  have hsI : s ∈ profileTimeInterval T := ⟨hs.1.le, by linarith [hs.2, hL]⟩
  -- The curve defining D_0 A agrees eventually near 0 with F (s + τ).
  have hcurve : (fun τ : ℝ => impulseA Φ R L i k (s + τ)
      (fun r => Φ (s + τ) s (Z r))) =ᶠ[𝓝 0] fun τ => F (s + τ) := by
    have hδ : 0 < min (s / 2) ((T + 1 - L - s) / 2) :=
      lt_min (by linarith [hs.1]) (by linarith [hs.2])
    have hball : ∀ᶠ τ : ℝ in 𝓝 0, τ ∈ Metric.ball (0 : ℝ) (min (s / 2) ((T + 1 - L - s) / 2)) :=
      Metric.ball_mem_nhds 0 hδ
    filter_upwards [hball] with τ hτ
    have hτabs : |τ| < min (s / 2) ((T + 1 - L - s) / 2) := by
      simpa [Real.dist_eq] using hτ
    have hτ1 : |τ| < s / 2 := lt_of_lt_of_le hτabs (min_le_left _ _)
    have hτ2 : |τ| < (T + 1 - L - s) / 2 := lt_of_lt_of_le hτabs (min_le_right _ _)
    have hτlow : -(s / 2) < τ := (abs_lt.mp hτ1).1
    have hτup : τ < (T + 1 - L - s) / 2 := (abs_lt.mp hτ2).2
    -- rewrite the impulse integrand via the cocycle property
    have hcomp : ∀ u ∈ Set.uIcc (0 : ℝ) L,
        R (s + τ + u) (Φ (s + τ + u) (s + τ) (Φ (s + τ) s (Z i)))
            (Φ (s + τ + u) (s + τ) (Φ (s + τ) s (Z k))) =
          R (s + τ + u) (Φ (s + τ + u) s (Z i))
            (Φ (s + τ + u) s (Z k)) := by
      intro u hu
      rw [Set.uIcc_of_le hL.le] at hu
      have hmid : s + τ ∈ profileTimeInterval T := by
        refine ⟨?_, ?_⟩
        · linarith [hs.1, hτlow]
        · have h1 : s + (T + 1 - L - s) / 2 = (s + T + 1 - L) / 2 := by ring
          have h2 : (s + T + 1 - L) / 2 < T + 1 := by linarith [hs.2, hL]
          have hτs : s + τ < s + (T + 1 - L - s) / 2 := by linarith [hτup]
          rw [h1] at hτs
          exact le_of_lt (lt_trans hτs h2)
      have htop : s + τ + u ∈ profileTimeInterval T := by
        refine ⟨?_, ?_⟩
        · linarith [hs.1, hτlow, hu.1]
        · have h1 : s + (T + 1 - L - s) / 2 + u ≤ s + (T + 1 - L - s) / 2 + L := by
            linarith [hu.2]
          have h2 : s + (T + 1 - L - s) / 2 + L = (s + T + 1 + L) / 2 := by ring
          have h3 : (s + T + 1 + L) / 2 < T + 1 := by linarith [hs.2]
          have hτs : s + τ + u < s + (T + 1 - L - s) / 2 + L := by
            linarith [hτup, hu.2]
          rw [h2] at hτs
          exact le_of_lt (lt_trans hτs h3)
      rw [hΦ.composition (s + τ + u) htop (s + τ) hmid s hsI (Z i),
          hΦ.composition (s + τ + u) htop (s + τ) hmid s hsI (Z k)]
    -- show the two integrals agree
    have hAeq : impulseA Φ R L i k (s + τ) (fun r => Φ (s + τ) s (Z r)) =
        ∫ v in (s + τ)..(s + τ + L), (1 - (v - (s + τ)) / L) • g v := by
      unfold impulseA
      -- substitute v = u + (s+τ)
      have h1 : ∀ u ∈ Set.uIcc (0 : ℝ) L,
          (1 - u / L) • R (s + τ + u) (Φ (s + τ + u) (s + τ) (Φ (s + τ) s (Z i)))
              (Φ (s + τ + u) (s + τ) (Φ (s + τ) s (Z k))) =
            (1 - u / L) • g (u + (s + τ)) := by
        intro u hu
        rw [hcomp u hu]
        have hu'' : u + (s + τ) = s + τ + u := by ring
        simp only [g]
        rw [hu'']
      rw [show (∫ u in (0 : ℝ)..L,
          (1 - u / L) • R (s + τ + u) (Φ (s + τ + u) (s + τ) (Φ (s + τ) s (Z i)))
              (Φ (s + τ + u) (s + τ) (Φ (s + τ) s (Z k))))
          = ∫ u in (0 : ℝ)..L, (1 - u / L) • g (u + (s + τ)) from
          intervalIntegral.integral_congr (by intro u hu; exact h1 u hu)]
      have hφ : ∀ u : ℝ, (1 - u / L) • g (u + (s + τ)) =
          (fun v : ℝ => (1 - (v - (s + τ)) / L) • g v) (u + (s + τ)) := by
        intro u
        congr 2
        ring
      rw [show (∫ u in (0 : ℝ)..L, (1 - u / L) • g (u + (s + τ))) =
          ∫ u in (0 : ℝ)..L, (fun v : ℝ => (1 - (v - (s + τ)) / L) • g v) (u + (s + τ)) from
          intervalIntegral.integral_congr (by intro u hu; exact hφ u)]
      rw [intervalIntegral.integral_comp_add_right
        (fun v : ℝ => (1 - (v - (s + τ)) / L) • g v) (s + τ)]
      simp [add_comm]
    rw [hAeq]
  have hcurve' : HasDerivAt (fun τ : ℝ => impulseA Φ R L i k (s + τ)
      (fun r => Φ (s + τ) s (Z r))) (-g s + L⁻¹ • ∫ v in s..(s + L), g v) 0 := by
    have hc : HasDerivAt (fun τ : ℝ => F (s + τ))
        (-g s + L⁻¹ • ∫ v in s..(s + L), g v) 0 := by
      have htrans : HasDerivAt (fun τ : ℝ => s + τ) 1 0 := by
        simpa using (hasDerivAt_id (x := (0 : ℝ))).const_add s
      have hF' : HasDerivAt F (-g s + L⁻¹ • ∫ v in s..(s + L), g v) (s + 0) := by
        simpa using hF
      have hcomp2 := HasDerivAt.scomp (0 : ℝ) hF' htrans
      convert hcomp2 using 1
      · ext τ; rfl
      · simp
    exact hc.congr_of_eventuallyEq hcurve
  -- identify D0P with this derivative
  unfold D0P
  rw [hcurve'.deriv]
  -- identify the integral with impulseU
  have hU : L⁻¹ • ∫ v in s..(s + L), g v = impulseU Φ R L i k s Z := by
    unfold impulseU
    congr 1
    have hsub : ∫ v in s..(s + L), g v =
        ∫ u in (0 : ℝ)..L, g (u + s) := by
      rw [intervalIntegral.integral_comp_add_right g s]
      simp [add_comm]
    rw [hsub]
    apply intervalIntegral.integral_congr
    intro u hu
    simp [g, add_comm u s]
  rw [hU]
  have hg : g s = retainedR R i k s Z := by
    simp only [g, retainedR]
    rw [hΦ.identity s hsI (Z i), hΦ.identity s hsI (Z k)]
  rw [hg]
  abel

end RieszChaos.N1
