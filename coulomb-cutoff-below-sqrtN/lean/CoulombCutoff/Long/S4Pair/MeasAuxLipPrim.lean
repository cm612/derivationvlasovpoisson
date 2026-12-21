module

public import CoulombCutoff.Long.S4Pair.MeasAuxLipRel

/-!
# `P^l` is locally Lipschitz given a Lipschitz centred kernel (auxiliary to node B.2.1)

Auxiliary to `PairEnv.measAuxAe_primP_locLip` (`MeasAuxAe`); realises no numbered statement.
Abstract form: if `U_σ(a, b)` is bounded, jointly continuous in `(σ, a, b)` and Lipschitz in
`(a, b)` uniformly in `σ ∈ [0, T + l]`, then
`(t, z, z') ↦ ∫_0^l (1 - s/l) U_{t+s}(φ_{t+s,t} z, φ_{t+s,t} z') ds` is locally Lipschitz on
`[0, T] × Phase × Phase`.  No Lipschitz continuity of `U` in `σ` is needed: substituting
`σ = t + s` moves the `t`-dependence into the endpoints, the weight `1 - (σ - t)/l` and the
characteristics `φ_{σ,t}` (Lipschitz in `(t, z)` uniformly in `σ`, `MeasAuxLipFlow`).

Main declarations: `shift_integral_diff`, `locLip_timeIntegral_Icc`, `locLip_timeIntegral`.
-/

@[expose] public section

namespace CoulombCutoff

open Set MeasureTheory Filter Topology

/-- Shifted-window difference of interval integrals. -/
theorem shift_integral_diff {G G' : ℝ → ℝ} {a a' l c d D B : ℝ} (hl : 0 ≤ l)
    (hG : IntervalIntegrable G volume a (a + l))
    (hG' : ∀ x ∈ Icc c d, ∀ y ∈ Icc c d, IntervalIntegrable G' volume x y)
    (ha : a ∈ Icc c d) (ha' : a' ∈ Icc c d) (hal : a + l ∈ Icc c d) (hal' : a' + l ∈ Icc c d)
    (hGG : ∀ σ ∈ Icc a (a + l), |G σ - G' σ| ≤ D) (hB : ∀ σ ∈ Icc c d, |G' σ| ≤ B) :
    |(∫ σ in a..a + l, G σ) - ∫ σ in a'..a' + l, G' σ| ≤ l * D + 2 * B * |a - a'| := by
  have h1 := intervalIntegral.integral_add_adjacent_intervals (hG' a ha a' ha')
    (hG' a' ha' (a + l) hal)
  have h2 := intervalIntegral.integral_add_adjacent_intervals (hG' a' ha' (a + l) hal)
    (hG' (a + l) hal (a' + l) hal')
  have h3 := intervalIntegral.integral_sub hG (hG' a ha (a + l) hal)
  have key : (∫ σ in a..a + l, G σ) - ∫ σ in a'..a' + l, G' σ =
      (∫ σ in a..a + l, (G σ - G' σ)) + (∫ σ in a..a', G' σ) -
        ∫ σ in (a + l)..(a' + l), G' σ := by
    rw [h3]; linarith
  have b1 : |∫ σ in a..a + l, (G σ - G' σ)| ≤ D * l := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + l)
      (f := fun σ => G σ - G' σ) (C := D) (fun σ hσ => by
        rw [uIoc_of_le (by linarith)] at hσ
        rw [Real.norm_eq_abs]; exact hGG σ ⟨hσ.1.le, hσ.2⟩)
    rw [Real.norm_eq_abs, show a + l - a = l by ring, abs_of_nonneg hl] at this
    exact this
  have b2 : |∫ σ in a..a', G' σ| ≤ B * |a' - a| := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a') (f := G')
      (C := B) (fun σ hσ => by
        rw [Real.norm_eq_abs]
        exact hB σ ((uIcc_subset_Icc ha ha') (uIoc_subset_uIcc hσ)))
    rwa [Real.norm_eq_abs] at this
  have b3 : |∫ σ in (a + l)..(a' + l), G' σ| ≤ B * |a' - a| := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a + l) (b := a' + l)
      (f := G') (C := B) (fun σ hσ => by
        rw [Real.norm_eq_abs]
        exact hB σ ((uIcc_subset_Icc hal hal') (uIoc_subset_uIcc hσ)))
    rw [Real.norm_eq_abs, show a' + l - (a + l) = a' - a by ring] at this
    exact this
  rw [key, abs_sub_comm a a']
  calc _ ≤ |∫ σ in a..a + l, (G σ - G' σ)| + |∫ σ in a..a', G' σ| +
        |∫ σ in (a + l)..(a' + l), G' σ| := by
          refine (abs_sub _ _).trans ?_
          gcongr; exact abs_add_le _ _
    _ ≤ D * l + B * |a' - a| + B * |a' - a| := by linarith
    _ = _ := by ring

/-- **`P^l`-type time integrals are locally Lipschitz on closed time intervals**, given a bounded, continuous,
`(a, b)`-Lipschitz centred kernel `U_σ(a, b)` on `σ ∈ [0, T + l]` (see the module docstring). -/
theorem locLip_timeIntegral_Icc {ω : ℝ} {F : ℝ → Phase → ℝ} (hF : IsClassicalVPSolution ω F)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : IsVlasovCharacteristic ω F φ) {T l BU LU : ℝ}
    (hT : 0 < T) (hl : 0 < l) {U : ℝ → Phase → Phase → ℝ}
    (hUc : ContinuousOn (fun p : ℝ × Phase × Phase => U p.1 p.2.1 p.2.2)
      (Icc 0 (T + l) ×ˢ (univ : Set (Phase × Phase))))
    (hUb : ∀ σ ∈ Icc 0 (T + l), ∀ a b, |U σ a b| ≤ BU)
    (hUL : ∀ σ ∈ Icc 0 (T + l), ∀ a a' b b',
      |U σ a b - U σ a' b'| ≤ LU * (dist a a' + dist b b')) :
    LocallyLipschitzOn (Icc (0 : ℝ) T ×ˢ (univ : Set (Phase × Phase)))
      (fun q : ℝ × Phase × Phase =>
        ∫ s in (0 : ℝ)..l, (1 - s / l) * U (q.1 + s) (φ (q.1 + s) q.1 q.2.1)
          (φ (q.1 + s) q.1 q.2.2)) := by
  set Tf : ℝ := T + l with hTf
  have hTf0 : 0 ≤ Tf := by positivity
  -- normalise the constants
  set B₀ : ℝ := max BU 0 with hB₀
  set L₀ : ℝ := max LU 0 with hL₀
  have hB₀0 : 0 ≤ B₀ := le_max_right _ _
  have hL₀0 : 0 ≤ L₀ := le_max_right _ _
  have hUb' : ∀ σ ∈ Icc 0 Tf, ∀ a b, |U σ a b| ≤ B₀ := fun σ hσ a b =>
    (hUb σ hσ a b).trans (le_max_left _ _)
  have hUL' : ∀ σ ∈ Icc 0 Tf, ∀ a a' b b',
      |U σ a b - U σ a' b'| ≤ L₀ * (dist a a' + dist b b') := fun σ hσ a a' b b' =>
    (hUL σ hσ a a' b b').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  set Bw : ℝ := 1 + Tf / l with hBw
  have hBw1 : 1 ≤ Bw := by rw [hBw]; have : 0 ≤ Tf / l := by positivity
                           linarith
  -- the integrand after the substitution `σ = t + s`
  set Ft : ℝ → ℝ → Phase → Phase → ℝ := fun σ t z z' =>
    (1 - (σ - t) / l) * U σ (φ σ t z) (φ σ t z') with hFt
  have hP : ∀ t z z', ∫ s in (0 : ℝ)..l, (1 - s / l) * U (t + s) (φ (t + s) t z) (φ (t + s) t z') =
      ∫ σ in t..t + l, Ft σ t z z' := by
    intro t z z'
    have := intervalIntegral.integral_comp_add_left (fun σ => Ft σ t z z') t (a := 0) (b := l)
    rw [add_zero] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [hFt, add_sub_cancel_left]
  -- weights and the integrand are bounded and continuous
  have hwb : ∀ σ ∈ Icc 0 Tf, ∀ t ∈ Icc 0 Tf, |1 - (σ - t) / l| ≤ Bw := by
    intro σ hσ t ht
    have h1 : |(σ - t) / l| ≤ Tf / l := by
      rw [abs_div, abs_of_pos hl]
      gcongr
      rw [abs_le]; constructor <;> linarith [hσ.1, hσ.2, ht.1, ht.2]
    calc |1 - (σ - t) / l| ≤ |(1 : ℝ)| + |(σ - t) / l| := abs_sub _ _
      _ ≤ Bw := by rw [abs_one, hBw]; linarith
  have hFb : ∀ σ ∈ Icc 0 Tf, ∀ t ∈ Icc 0 Tf, ∀ z z', |Ft σ t z z'| ≤ Bw * B₀ := by
    intro σ hσ t ht z z'
    simp only [hFt, abs_mul]
    exact mul_le_mul (hwb σ hσ t ht) (hUb' σ hσ _ _) (abs_nonneg _) (by linarith)
  have hφc := IsVlasovCharacteristic.continuous_aux hF hφ
  have hFc : ∀ t z z', ContinuousOn (fun σ => Ft σ t z z') (Icc 0 Tf) := by
    intro t z z'
    have h1 : ContinuousOn (fun σ : ℝ => (σ, φ σ t z, φ σ t z')) (Icc 0 Tf) := by
      refine Continuous.continuousOn ?_
      exact continuous_id.prodMk ((hφc.comp (by fun_prop : Continuous fun σ : ℝ => (σ, t, z))).prodMk
        (hφc.comp (by fun_prop : Continuous fun σ : ℝ => (σ, t, z'))))
    have h2 := hUc.comp h1 (fun σ hσ => ⟨hσ, mem_univ _⟩)
    exact (continuousOn_const.sub ((continuousOn_id.sub continuousOn_const).div_const l)).mul h2
  have hFi : ∀ t z z', ∀ x ∈ Icc 0 Tf, ∀ y ∈ Icc 0 Tf,
      IntervalIntegrable (fun σ => Ft σ t z z') volume x y := by
    intro t z z' x hx y hy
    exact ((hFc t z z').mono (uIcc_subset_Icc hx hy)).intervalIntegrable
  -- flow Lipschitz
  intro q₀ hq₀
  set ρ : ℝ := max ‖q₀.2.1‖ ‖q₀.2.2‖ + 1 with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  obtain ⟨M, hM0, hM⟩ := flow_lipschitz_box hF hφ hTf0 hρ0
  refine ⟨(l * (B₀ / l + 4 * Bw * L₀ * M) + 2 * (Bw * B₀)).toNNReal,
    Metric.ball q₀ 1 ∩ (Icc (0 : ℝ) T ×ˢ (univ : Set (Phase × Phase))),
    inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ one_pos)) self_mem_nhdsWithin,
    ?_⟩
  have hLn : 0 ≤ l * (B₀ / l + 4 * Bw * L₀ * M) + 2 * (Bw * B₀) := by positivity
  refine LipschitzOnWith.of_dist_le_mul fun q hq q' hq' => ?_
  rw [Real.coe_toNNReal _ hLn]
  have hqb := ball_subset_lipBox q₀ hq.1
  have hqb' := ball_subset_lipBox q₀ hq'.1
  obtain ⟨⟨ht0, htT⟩, -⟩ := hq.2
  obtain ⟨⟨ht0', htT'⟩, -⟩ := hq'.2
  have htm : q.1 ∈ Icc 0 Tf := ⟨ht0, by linarith⟩
  have htm' : q'.1 ∈ Icc 0 Tf := ⟨ht0', by linarith⟩
  have htl : q.1 + l ∈ Icc 0 Tf := ⟨by linarith, by linarith⟩
  have htl' : q'.1 + l ∈ Icc 0 Tf := ⟨by linarith, by linarith⟩
  have htf : ∀ r ∈ Icc 0 Tf, r ∈ Icc (-Tf) Tf := fun r hr => ⟨by linarith [hr.1], hr.2⟩
  set δ := dist q q' with hδ
  have hδ0 : 0 ≤ δ := dist_nonneg
  have d1 := lipBox_dist_fst q q'
  have d2 := lipBox_dist_snd_fst q q'
  have d3 := lipBox_dist_snd_snd q q'
  rw [Real.dist_eq]
  show |(fun q : ℝ × Phase × Phase => ∫ s in (0 : ℝ)..l, (1 - s / l) * U (q.1 + s)
      (φ (q.1 + s) q.1 q.2.1) (φ (q.1 + s) q.1 q.2.2)) q - (fun q : ℝ × Phase × Phase =>
      ∫ s in (0 : ℝ)..l, (1 - s / l) * U (q.1 + s)
      (φ (q.1 + s) q.1 q.2.1) (φ (q.1 + s) q.1 q.2.2)) q'| ≤ _
  simp only [hP]
  have hmain := shift_integral_diff (G := fun σ => Ft σ q.1 q.2.1 q.2.2)
    (G' := fun σ => Ft σ q'.1 q'.2.1 q'.2.2) (a := q.1) (a' := q'.1) (l := l) (c := 0) (d := Tf)
    (D := (B₀ / l + 4 * Bw * L₀ * M) * δ) (B := Bw * B₀) hl.le
    (hFi _ _ _ _ htm _ htl) (hFi _ _ _) htm htm' htl htl' ?_ (fun σ hσ => ?_)
  · refine hmain.trans ?_
    have e1 : |q.1 - q'.1| ≤ δ := d1
    nlinarith [mul_nonneg (zero_le_one.trans hBw1) hB₀0, mul_nonneg hB₀0 hl.le]
  · intro σ hσ
    have hσ' : σ ∈ Icc 0 Tf := ⟨by linarith [hσ.1, htm.1], by linarith [hσ.2, htl.2]⟩
    have hσf := htf σ hσ'
    have e1 := hM σ hσf σ hσf q.1 (htf _ htm) q'.1 (htf _ htm') q.2.1 q'.2.1
      (hqb.2.1) (hqb'.2.1)
    have e2 := hM σ hσf σ hσf q.1 (htf _ htm) q'.1 (htf _ htm') q.2.2 q'.2.2
      (hqb.2.2) (hqb'.2.2)
    rw [sub_self, abs_zero, add_zero] at e1 e2
    have hU1 := hUL' σ hσ' (φ σ q.1 q.2.1) (φ σ q'.1 q'.2.1) (φ σ q.1 q.2.2) (φ σ q'.1 q'.2.2)
    have hUq := hUb' σ hσ' (φ σ q'.1 q'.2.1) (φ σ q'.1 q'.2.2)
    have hwq' := hwb σ hσ' q'.1 htm'
    have hdd : dist (φ σ q.1 q.2.1) (φ σ q'.1 q'.2.1) + dist (φ σ q.1 q.2.2) (φ σ q'.1 q'.2.2) ≤
        4 * M * δ := by nlinarith
    have hw12 : |(1 - (σ - q.1) / l) - (1 - (σ - q'.1) / l)| ≤ δ / l := by
      have : (1 - (σ - q.1) / l) - (1 - (σ - q'.1) / l) = (q.1 - q'.1) / l := by ring
      rw [this, abs_div, abs_of_pos hl]
      gcongr
    simp only [hFt]
    set A := U σ (φ σ q.1 q.2.1) (φ σ q.1 q.2.2) with hA
    set A' := U σ (φ σ q'.1 q'.2.1) (φ σ q'.1 q'.2.2) with hA'
    have hAb : |A| ≤ B₀ := hUb' σ hσ' _ _
    calc |(1 - (σ - q.1) / l) * A - (1 - (σ - q'.1) / l) * A'|
        = |((1 - (σ - q.1) / l) - (1 - (σ - q'.1) / l)) * A +
            (1 - (σ - q'.1) / l) * (A - A')| := by congr 1; ring
      _ ≤ |((1 - (σ - q.1) / l) - (1 - (σ - q'.1) / l)) * A| +
            |(1 - (σ - q'.1) / l) * (A - A')| := abs_add_le _ _
      _ ≤ (δ / l) * B₀ + Bw * (L₀ * (4 * M * δ)) := by
          rw [abs_mul, abs_mul]
          refine add_le_add (mul_le_mul hw12 hAb (abs_nonneg _) (by positivity)) ?_
          exact mul_le_mul hwq' (hU1.trans (mul_le_mul_of_nonneg_left hdd hL₀0))
            (abs_nonneg _) (by linarith)
      _ = _ := by ring
  · exact hFb σ hσ q'.1 htm' _ _

/-- **`P^l`-type time integrals are locally Lipschitz**, given a bounded, continuous,
`(a, b)`-Lipschitz centred kernel `U_σ(a, b)` on `σ ∈ [0, T + l]` (see the module docstring). -/
theorem locLip_timeIntegral {ω : ℝ} {F : ℝ → Phase → ℝ} (hF : IsClassicalVPSolution ω F)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : IsVlasovCharacteristic ω F φ) {T l BU LU : ℝ}
    (hT : 0 < T) (hl : 0 < l) {U : ℝ → Phase → Phase → ℝ}
    (hUc : ContinuousOn (fun p : ℝ × Phase × Phase => U p.1 p.2.1 p.2.2)
      (Icc 0 (T + l) ×ˢ (univ : Set (Phase × Phase))))
    (hUb : ∀ σ ∈ Icc 0 (T + l), ∀ a b, |U σ a b| ≤ BU)
    (hUL : ∀ σ ∈ Icc 0 (T + l), ∀ a a' b b',
      |U σ a b - U σ a' b'| ≤ LU * (dist a a' + dist b b')) :
    LocallyLipschitzOn (Ioo (0 : ℝ) T ×ˢ (univ : Set (Phase × Phase)))
      (fun q : ℝ × Phase × Phase =>
        ∫ s in (0 : ℝ)..l, (1 - s / l) * U (q.1 + s) (φ (q.1 + s) q.1 q.2.1)
          (φ (q.1 + s) q.1 q.2.2)) :=
  (locLip_timeIntegral_Icc hF hφ hT hl hUc hUb hUL).mono
    (Set.prod_mono Ioo_subset_Icc_self subset_rfl)

end CoulombCutoff
