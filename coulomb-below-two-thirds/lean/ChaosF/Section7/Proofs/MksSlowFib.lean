module

public import ChaosF.Section7.RestartDefs
public import ChaosF.Section7.Proofs.MktThirdClass
public import ChaosF.Section7.Proofs.TasmForest

/-! # Clause `slow` of `MarkSums`: the slow event and the fibre masses

`mks_E`: the two marks make a slow encounter (union over dyadic radii `y = d 2^e` of: launch speed difference
`≤ 2 u_m d / y`, a visit within `3y` on the step).  `mks_fib_E` its fibre mass `≤ C K h u_m⁴ d²`;
`mks_fib_visit` the fibres of a plain and of a slow coarse visit; `mks_fib_rel` the fibre of a marked visit whose launch
velocity is close to that of a third mark. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.S6 ChaosF.S7
open Set MeasureTheory Classical
open scoped ENNReal

/-- The slow encounter of two marks. -/
def mks_E (F : Pred) (s a b h d um : ℝ) (K : ℕ) (w w' : Phase) : Prop :=
  ∃ e : Fin K, (d * 2 ^ (e : ℕ)) ^ 2 ≤ 2 * um * d * h ∧ ‖w.2 - w'.2‖ ≤ 2 * um * d / (d * 2 ^ (e : ℕ)) ∧
    ∃ t ∈ Icc a b, ‖(F.E.φ t s w).1 - (F.E.φ t s w').1‖ ≤ 3 * (d * 2 ^ (e : ℕ))

theorem mks_E_symm (F : Pred) (s a b h d um : ℝ) (K : ℕ) (w w' : Phase) (hw : mks_E F s a b h d um K w w') :
    mks_E F s a b h d um K w' w := by
  obtain ⟨e, h1, h2, t, ht, h3⟩ := hw
  exact ⟨e, h1, by rwa [norm_sub_rev], t, ht, by rwa [norm_sub_rev]⟩

theorem mks_E_meas {T pad : ℝ} {F : Pred} (hφ : ReferenceFlow T pad F.E.f F.E.φ) {s : ℝ}
    (hs : s ∈ paddedWindow T pad) (a b h d um : ℝ) (K : ℕ) (hI : Icc a b ⊆ paddedWindow T pad) :
    MeasurableSet {x : Phase × Phase | mks_E F s a b h d um K x.1 x.2} := by
  have : {x : Phase × Phase | mks_E F s a b h d um K x.1 x.2} = ⋃ e : Fin K,
      ({_x : Phase × Phase | (d * 2 ^ (e : ℕ)) ^ 2 ≤ 2 * um * d * h} ∩
      ({x : Phase × Phase | ‖x.1.2 - x.2.2‖ ≤ 2 * um * d / (d * 2 ^ (e : ℕ))} ∩
      {x : Phase × Phase | ∃ t ∈ Icc a b, ‖(F.E.φ t s x.1).1 - (F.E.φ t s x.2).1‖ ≤ 3 * (d * 2 ^ (e : ℕ))})) := by
    ext x
    simp only [mks_E, mem_setOf_eq, mem_iUnion, mem_inter_iff]
  rw [this]
  refine MeasurableSet.iUnion fun e => (MeasurableSet.const _).inter (MeasurableSet.inter ?_ ?_)
  · exact measurableSet_le ((measurable_snd.comp measurable_fst).sub (measurable_snd.comp measurable_snd)).norm
      measurable_const
  · exact mkt_visit_meas0 hφ hs a b _ hI

/-- Fibre of the slow encounter. -/
theorem mks_fib_E (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s a b h d um : ℝ) (K : ℕ) (w : Phase), N₀ ≤ N →
      F.Setup s P Bs T pad Cf cf N → a ∈ Icc F.α F.θ → b ≤ F.θ → b - a ≤ h → 0 < h → h ≤ scTau N → 6 * Cf * scTau N * h ≤ 1 →
      0 < d → 0 < um →
      RepulsiveChaos.markLaw F.E.f s {w' | mks_E F s a b h d um K w w'} ≤
        ENNReal.ofReal (C * K * (h * um ^ 4 * d ^ 2)) := by
  obtain ⟨C, hC, N₁, hfib⟩ := tcl_fibre' P hP Bs T pad Cf cf
  obtain ⟨N₃, hpad⟩ := arr_probe_window P Bs T pad Cf cf
  obtain ⟨N₄, hscales⟩ := pth_work_scales Cf
  refine ⟨C * 11664, by positivity, N₁ + N₃ + N₄ + 3,
    fun F N s a b h d um K w hN hS ha hbθ hab hh0 hhτ hCh hd hum => ?_⟩
  have h3 : 3 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hN0 _
  have hτ1 : scTau N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num [eta])
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hN0 _
  have hτpad := (hpad F N s (by omega) hS).1
  have hCf := hS.env.data.C_pos
  have hCτ2 : Cf * scTau N ^ 2 ≤ 1 / 2 := by
    have h1 := (hscales N (by omega) hS.two).1
    have hB1 : scBf N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num [eta])
    have : 0 ≤ scRf N / scTau N := div_nonneg hR.le hτ.le
    have h2 : Cf * scTau N ≤ 1 / 4 := by linarith
    have := mul_le_mul_of_nonneg_left hτ1 (mul_nonneg hCf.le hτ.le)
    nlinarith
  have hθ : F.θ ≤ F.α + scTau N := by linarith [hS.ok.length]
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, t₀ = min a (F.α + scTau N - h) := ⟨_, rfl⟩
  have ht0α : F.α ≤ t₀ := by rw [ht₀]; exact le_min ha.1 (by linarith)
  have ht0τ : t₀ + h ≤ F.α + scTau N := by
    have : t₀ ≤ F.α + scTau N - h := by rw [ht₀]; exact min_le_right _ _
    linarith
  have hwin : ∀ t ∈ Icc a b, t ≤ F.α + scTau N → t ∈ Icc t₀ (t₀ + h) := by
    intro t ht htτ
    refine ⟨?_, ?_⟩
    · rw [ht₀]; exact (min_le_left _ _).trans ht.1
    · have : t - h ≤ t₀ := by
        rw [ht₀]
        exact le_min (by linarith [ht.2]) (by linarith)
      linarith
  obtain ⟨V, hV⟩ : ∃ V : Fin K → Set Phase, V = fun e : Fin K => {w' | (d * 2 ^ (e : ℕ)) ^ 2 ≤ 2 * um * d * h ∧
      ∃ t ∈ Icc t₀ (t₀ + h), ‖(F.E.φ t s w).1 - (F.E.φ t s w').1‖ ≤ 3 * (d * 2 ^ (e : ℕ)) ∧
        ‖(F.E.φ t s w).2 - (F.E.φ t s w').2‖ ≤ 6 * um * d / (d * 2 ^ (e : ℕ))} := ⟨_, rfl⟩
  have hsub : {w' | mks_E F s a b h d um K w w'} ⊆ ⋃ e ∈ (Finset.univ : Finset (Fin K)), V e := by
    rintro w' ⟨e, hy, hv, t, ht, hx⟩
    refine mem_iUnion₂.2 ⟨e, Finset.mem_univ _, ?_⟩
    rw [hV]
    have hy0 : 0 < d * 2 ^ (e : ℕ) := mul_pos hd (pow_pos (by norm_num) _)
    -- the visit is in the window: `t ∈ [a, b]` and `b ≤ a + h`
    have htα : F.α ≤ t := ha.1.trans ht.1
    have htτ : t ≤ F.α + scTau N := (ht.2.trans hbθ).trans hθ
    refine ⟨hy, ?_⟩
    refine ⟨t, hwin t ht htτ, hx, ?_⟩
    have h1 := tasm_rel_vel s P Bs T pad Cf cf hS w w' t (3 * (d * 2 ^ (e : ℕ))) ⟨htα, htτ⟩ hτpad hτ.le hCτ2 hx
    refine h1.trans ?_
    have h2 : Cf * scTau N * (3 * (d * 2 ^ (e : ℕ))) ≤ um * d / (d * 2 ^ (e : ℕ)) := by
      rw [le_div_iff₀ hy0]
      have h4 := mul_le_mul_of_nonneg_left hy (mul_nonneg hCf.le hτ.le)
      have h5 := mul_le_mul_of_nonneg_right hCh (mul_pos hum hd).le
      nlinarith
    have e1 : 6 * um * d / (d * 2 ^ (e : ℕ)) =
        2 * (2 * um * d / (d * 2 ^ (e : ℕ)) + um * d / (d * 2 ^ (e : ℕ))) := by ring
    rw [e1]
    linarith
  have hbound : ∀ e : Fin K, RepulsiveChaos.markLaw F.E.f s (V e) ≤
      ENNReal.ofReal (C * 11664 * (h * um ^ 4 * d ^ 2)) := by
    intro e
    by_cases hy : (d * 2 ^ (e : ℕ)) ^ 2 ≤ 2 * um * d * h
    swap
    · have : V e = ∅ := by rw [hV]; ext w'; simp [hy]
      rw [this]; simp
    have hy0 : 0 < d * 2 ^ (e : ℕ) := mul_pos hd (pow_pos (by norm_num) _)
    have hdy : d ≤ d * 2 ^ (e : ℕ) := le_mul_of_one_le_right hd.le (one_le_pow₀ (by norm_num))
    obtain ⟨y, hydef⟩ : ∃ y : ℝ, y = d * 2 ^ (e : ℕ) := ⟨_, rfl⟩
    rw [← hydef] at hy hy0 hdy
    have hU : 0 < 6 * um * d / y := div_pos (by positivity) hy0
    have hr : 3 * y ≤ (t₀ + h - t₀) * (6 * um * d / y) := by
      rw [add_sub_cancel_left, mul_div_assoc', le_div_iff₀ hy0]
      nlinarith [mul_pos (mul_pos hum hd) hh0]
    have h1 := hfib F N s t₀ (t₀ + h) (3 * y) (6 * um * d / y) w (by omega) hS ht0α (by linarith) ht0τ
      (by positivity) hU hr
    refine (measure_mono (fun w' hw' => ?_)).trans (h1.trans (ENNReal.ofReal_le_ofReal ?_))
    · rw [hV] at hw'
      rw [hydef]
      exact hw'.2
    rw [add_sub_cancel_left]
    have hmin : (6 * um * d / y) * min 1 ((6 * um * d / y) ^ 3) ≤ (6 * um * d / y) ^ 4 := by
      have := mul_le_mul_of_nonneg_left (min_le_right (1 : ℝ) ((6 * um * d / y) ^ 3)) hU.le
      exact this.trans (le_of_eq (by ring))
    refine (mul_le_mul_of_nonneg_left hmin (show 0 ≤ C * h * (3 * y) ^ 2 from
      mul_nonneg (mul_nonneg hC.le hh0.le) (sq_nonneg _))).trans ?_
    have e1 : C * h * (3 * y) ^ 2 * (6 * um * d / y) ^ 4 = C * 11664 * (h * um ^ 4 * d ^ 4 / y ^ 2) := by
      field_simp
      ring
    rw [e1]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_iff₀ (pow_pos hy0 2)]
    have h4 := pow_le_pow_left₀ hd.le hdy 2
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ h * um ^ 4 * d ^ 2 by positivity)
    have e2 : h * um ^ 4 * d ^ 4 = h * um ^ 4 * d ^ 2 * d ^ 2 := by ring
    rw [e2]
    exact h5
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun e _ => hbound e).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-- **Fibre of the marked label** whose launch velocity is close to that of `y`: a visit of `x` within `5R` on a short
window. -/
theorem mks_fib_mix (P : Prof) (_hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s h' t₁ u : ℝ) (x y : Phase), N₀ ≤ N →
      F.Setup s P Bs T pad Cf cf N → scRf N ≤ h' → F.α ≤ t₁ → t₁ + 8 * h' ≤ F.α + scTau N →
      scRf N ≤ scTau N → Cf * scTau N ≤ u → Cf * scTau N ≤ 1 / 4 → ‖x.2‖ ≤ logScale N ^ 2 →
      RepulsiveChaos.markLaw F.E.f s {z | ‖z.2‖ ≤ logScale N ^ 2 ∧ ‖y.2 - z.2‖ ≤ 2 * u ∧
          ∃ t ∈ Icc t₁ (t₁ + 8 * h'), ‖(F.E.φ t s x).1 - (F.E.φ t s z).1‖ ≤ 5 * scRf N} ≤
        ENNReal.ofReal (C * logScale N ^ 2 * h' * scRf N ^ 2 * u ^ 3) := by
  obtain ⟨N₃, hpad⟩ := arr_probe_window P Bs T pad Cf cf
  obtain ⟨CK, hCK⟩ : ∃ CK : ℝ, CK = |Cf| * RepulsiveChaos.spatialBallConstant ^ 2 + 1 := ⟨_, rfl⟩
  have hCK0 : 0 < CK := by rw [hCK]; positivity
  refine ⟨10 * CK * 157464, by positivity, N₃ + 3,
    fun F N s h' t₁ u x y hN hS hRh ht1 ht2 hRτ hu hCτ hx2 => ?_⟩
  have h3 : 3 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨hL1, -, -⟩ := tasm_logScale N h3
  have hL2 : 1 ≤ logScale N ^ 2 := one_le_pow₀ hL1
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hN0 _
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hN0 _
  have hτpad := (hpad F N s (by omega) hS).1
  have hCf := hS.env.data.C_pos
  have hh'0 : 0 < h' := hR.trans_le hRh
  have hu0 : 0 < u := (mul_pos hCf hτ).trans_le hu
  have hsp : s ∈ paddedWindow F.E.T pad := by
    have := hS.env.data.pad_pos
    exact ⟨by linarith [hS.ok.start, hS.mem.1], by linarith [hS.ok.stop, hS.mem.2]⟩
  have hsI : s ∈ Icc F.α (F.α + scTau N) := ⟨hS.mem.1, by linarith [hS.mem.2, hS.ok.length]⟩
  have hself : ∀ z : Phase, F.E.φ s s z = z := fun z => hS.env.flow.self s hsp z
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = scRf N / logScale N ^ 2 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδR : δ ≤ scRf N := by rw [hδ]; exact div_le_self hR.le hL2
  have hδL : logScale N ^ 2 * δ = scRf N := by rw [hδ]; field_simp
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌈8 * h' / δ⌉₊ + 1 := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ℕ → Set Phase, V = fun m : ℕ => {z | t₁ + (m : ℝ) * δ ≤ t₁ + 8 * h' ∧
      ‖(F.E.φ (t₁ + m * δ) s z).1 - (F.E.φ (t₁ + m * δ) s x).1‖ ≤ 9 * scRf N ∧
      ‖(F.E.φ (t₁ + m * δ) s z).2 - (F.E.φ (t₁ + m * δ) s y).2‖ ≤ 6 * u} := ⟨_, rfl⟩
  have hsub : {z : Phase | ‖z.2‖ ≤ logScale N ^ 2 ∧ ‖y.2 - z.2‖ ≤ 2 * u ∧
      ∃ t ∈ Icc t₁ (t₁ + 8 * h'), ‖(F.E.φ t s x).1 - (F.E.φ t s z).1‖ ≤ 5 * scRf N} ⊆
        ⋃ m ∈ Finset.range M, V m := by
    intro z hz
    obtain ⟨hz2, hyz, t, ht, hvis⟩ := hz
    have htI : t ∈ Icc F.α (F.α + scTau N) := ⟨ht1.trans ht.1, ht.2.trans ht2⟩
    have hsp2 : ∀ w : Phase, ‖w.2‖ ≤ logScale N ^ 2 → ‖w.2‖ + Cf * scTau N ≤ 2 * logScale N ^ 2 :=
      fun w hw => by linarith
    obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌊(t - t₁) / δ⌋₊ := ⟨_, rfl⟩
    have hm1 : (m : ℝ) * δ ≤ t - t₁ := by
      have := Nat.floor_le (div_nonneg (sub_nonneg.2 ht.1) hδ0.le)
      rw [← hm, le_div_iff₀ hδ0] at this
      exact this
    have hm2 : t - t₁ < ((m : ℝ) + 1) * δ := by
      have := Nat.lt_floor_add_one ((t - t₁) / δ)
      rw [← hm, div_lt_iff₀ hδ0] at this
      exact this
    have hmM : m < M := by
      rw [hM]
      refine Nat.lt_succ_of_le ?_
      have : (m : ℝ) ≤ 8 * h' / δ := by
        rw [le_div_iff₀ hδ0]; linarith [ht.2]
      exact_mod_cast this.trans (Nat.le_ceil _)
    refine Set.mem_iUnion₂.2 ⟨m, Finset.mem_range.2 hmM, ?_⟩
    rw [hV]
    have hmδ : 0 ≤ (m : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ0.le
    have htm : t₁ + m * δ ∈ Icc t₁ (t₁ + 8 * h') := ⟨by linarith, by linarith [ht.2]⟩
    have htmI : t₁ + m * δ ∈ Icc F.α (F.α + scTau N) := ⟨ht1.trans htm.1, htm.2.trans ht2⟩
    have hdt : |t₁ + m * δ - t| ≤ δ := by
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    refine ⟨htm.2, ?_, ?_⟩
    · have hz1 := tasm_pos_drift s P Bs T pad Cf cf hS z hτpad _ (hsp2 z hz2) t (t₁ + m * δ) htI htmI
      have hx1 := tasm_pos_drift s P Bs T pad Cf cf hS x hτpad _ (hsp2 x hx2) t (t₁ + m * δ) htI htmI
      have h2 : 2 * logScale N ^ 2 * |t₁ + m * δ - t| ≤ 2 * scRf N := by
        refine (mul_le_mul_of_nonneg_left hdt (by positivity)).trans (le_of_eq ?_)
        rw [← hδL]; ring
      have hzt : ‖(F.E.φ t s z).1 - (F.E.φ t s x).1‖ ≤ 5 * scRf N := by rwa [norm_sub_rev]
      have h3' := norm_sub_le_norm_sub_add_norm_sub (F.E.φ (t₁ + m * δ) s z).1 (F.E.φ t s z).1
        (F.E.φ (t₁ + m * δ) s x).1
      have h4 := norm_sub_le_norm_sub_add_norm_sub (F.E.φ t s z).1 (F.E.φ t s x).1
        (F.E.φ (t₁ + m * δ) s x).1
      rw [norm_sub_rev (F.E.φ t s x).1 (F.E.φ (t₁ + m * δ) s x).1] at h4
      linarith
    · have hdv : ∀ w : Phase, ‖(F.E.φ (t₁ + m * δ) s w).2 - w.2‖ ≤ u := by
        intro w
        have h := tasm_vel_drift s P Bs T pad Cf cf hS w hτpad s (t₁ + m * δ) hsI htmI
        rw [hself] at h
        refine h.trans ((mul_le_mul_of_nonneg_left ?_ hCf.le).trans hu)
        exact abs_le.2 ⟨by linarith [htmI.1, hsI.2], by linarith [htmI.2, hsI.1]⟩
      have t1 := norm_sub_le_norm_sub_add_norm_sub (F.E.φ (t₁ + m * δ) s z).2 z.2
        (F.E.φ (t₁ + m * δ) s y).2
      have t2 := norm_sub_le_norm_sub_add_norm_sub z.2 y.2 (F.E.φ (t₁ + m * δ) s y).2
      rw [norm_sub_rev z.2 y.2, norm_sub_rev y.2 (F.E.φ (t₁ + m * δ) s y).2] at t2
      linarith [hdv z, hdv y]
  have hbound : ∀ m, RepulsiveChaos.markLaw F.E.f s (V m) ≤
      ENNReal.ofReal (CK * 157464 * (scRf N ^ 3 * u ^ 3)) := by
    intro m
    by_cases hm : t₁ + m * δ ≤ t₁ + 8 * h'
    swap
    · have : V m = ∅ := by rw [hV]; ext z; simp [hm]
      rw [this]; simp
    have hmδ : 0 ≤ (m : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ0.le
    have htp : t₁ + m * δ ∈ paddedWindow F.E.T pad := by
      have := hS.env.data.pad_pos
      exact ⟨by linarith [hS.ok.start], by linarith [hS.ok.order, hS.ok.stop]⟩
    have htr := (coarse_reference_transport hS.env.data hS.env.flow hsp htp).2
    have hbox := visit_phase_box hS.env.data.toRepulsive hS.env.flow hsp htp htr
      (F.E.φ (t₁ + m * δ) s x).1 (F.E.φ (t₁ + m * δ) s y).2 (9 * scRf N) (6 * u) (by positivity) (by positivity)
    refine (measure_mono (fun z hz => ?_)).trans (hbox.trans (ENNReal.ofReal_le_ofReal ?_))
    · rw [hV] at hz
      exact hz.2
    have h1 : Cf * RepulsiveChaos.spatialBallConstant ^ 2 ≤ CK := by
      rw [hCK]
      have := mul_le_mul_of_nonneg_right (le_abs_self Cf) (sq_nonneg RepulsiveChaos.spatialBallConstant)
      linarith
    have e1 : CK * 157464 * (scRf N ^ 3 * u ^ 3) = CK * (9 * scRf N) ^ 3 * (6 * u) ^ 3 := by ring
    rw [e1]
    gcongr
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun m _ => hbound m).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hMb : (M : ℝ) ≤ 10 * (h' * logScale N ^ 2) / scRf N := by
    have h1 : 8 * h' / δ = 8 * (h' * logScale N ^ 2) / scRf N := by rw [hδ]; field_simp
    have h2 := (Nat.ceil_lt_add_one (show 0 ≤ 8 * h' / δ by positivity)).le
    have h4 : 2 ≤ 2 * (h' * logScale N ^ 2) / scRf N := by
      rw [le_div_iff₀ hR]
      have := hRh.trans (le_mul_of_one_le_right hh'0.le hL2)
      linarith
    have h5 : 10 * (h' * logScale N ^ 2) / scRf N =
        8 * (h' * logScale N ^ 2) / scRf N + 2 * (h' * logScale N ^ 2) / scRf N := by ring
    rw [hM]
    push_cast
    linarith
  have h0 : 0 ≤ CK * 157464 * (scRf N ^ 3 * u ^ 3) :=
    mul_nonneg (by positivity) (mul_nonneg (pow_nonneg hR.le _) (pow_nonneg hu0.le _))
  refine (mul_le_mul_of_nonneg_right hMb h0).trans (le_of_eq ?_)
  field_simp

/-- Degree of the four-label families: the fine partner `1` and the marked partner `2` are `A`-neighbours of the root
`0`, and label `3` is a `P`-neighbour of the label `c ∈ {0, 2}`. -/
theorem tasm_deg4 {N : ℕ} (A Pn : Fin N → Finset (Fin N)) (a m : ℕ) (c : Fin 4) (hc : c = 0 ∨ c = 2)
    (𝒯 : Finset (Fin 4 → Fin N))
    (h : ∀ τ ∈ 𝒯, τ 1 ∈ A (τ 0) ∧ τ 0 ∈ A (τ 1) ∧ τ 2 ∈ A (τ 0) ∧ τ 0 ∈ A (τ 2) ∧ τ 3 ∈ Pn (τ c) ∧
      τ c ∈ Pn (τ 3))
    (hA : ∀ r, (A r).card ≤ a) (hP : ∀ r, (Pn r).card ≤ m) (v : Fin N) :
    (𝒯.filter fun τ => ∃ i, τ i = v).card ≤ ((a + 1) * (m + 1)) * (a * a * m) := by
  obtain ⟨R, hR⟩ : ∃ R : Finset (Fin N), R = insert v (A v ∪ Pn v ∪ (Pn v).biUnion A) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : Fin N → Finset (Fin 4 → Fin N), W = fun r => 𝒯.filter fun τ => τ 0 = r := ⟨_, rfl⟩
  have hsub : (𝒯.filter fun τ => ∃ i, τ i = v) ⊆ R.biUnion W := by
    intro τ hτ
    obtain ⟨hτ, i, hi⟩ := Finset.mem_filter.1 hτ
    have hh := h τ hτ
    refine Finset.mem_biUnion.2 ⟨τ 0, ?_, hW ▸ Finset.mem_filter.2 ⟨hτ, rfl⟩⟩
    rw [hR, Finset.mem_insert, Finset.mem_union, Finset.mem_union, Finset.mem_biUnion]
    obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    · exact Or.inl hi
    · exact Or.inr (Or.inl (Or.inl (hi ▸ hh.2.1)))
    · exact Or.inr (Or.inl (Or.inl (hi ▸ hh.2.2.2.1)))
    · have h1 : τ c ∈ Pn v := hi ▸ hh.2.2.2.2.2
      rcases hc with rfl | rfl
      · exact Or.inr (Or.inl (Or.inr h1))
      · exact Or.inr (Or.inr ⟨_, h1, hh.2.2.2.1⟩)
  have hRc : R.card ≤ (a + 1) * (m + 1) := by
    rw [hR]
    refine (Finset.card_insert_le _ _).trans ?_
    have h1 := Finset.card_union_le (A v ∪ Pn v) ((Pn v).biUnion A)
    have h2 := Finset.card_union_le (A v) (Pn v)
    have h3 : ((Pn v).biUnion A).card ≤ m * a :=
      Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ a fun r _ => hA r).trans
        (Nat.mul_le_mul_right _ (hP v)))
    have h4 := hA v
    have h5 := hP v
    have e : (a + 1) * (m + 1) = m * a + a + m + 1 := by ring
    omega
  have hWc : ∀ r, (W r).card ≤ a * a * m := by
    intro r
    have hcard : ((A r).sigma fun x => (A r).sigma fun y => Pn (if c = 0 then r else y)).card ≤ a * a * m := by
      rw [Finset.card_sigma]
      refine (Finset.sum_le_card_nsmul _ _ (a * m) fun x _ => ?_).trans ?_
      · rw [Finset.card_sigma]
        exact (Finset.sum_le_card_nsmul _ _ m fun y _ => hP _).trans (Nat.mul_le_mul_right _ (hA r))
      · rw [mul_assoc]
        exact Nat.mul_le_mul_right _ (hA r)
    refine le_trans (Finset.card_le_card_of_injOn
      (fun τ => (⟨τ 1, τ 2, τ 3⟩ : Σ _ : Fin N, Σ _ : Fin N, Fin N))
      (fun τ hτ => ?_) (fun τ hτ τ' hτ' he => ?_)) hcard
    · rw [hW] at hτ
      obtain ⟨hτ, h0⟩ := Finset.mem_filter.1 hτ
      have hh := h τ hτ
      refine Finset.mem_sigma.2 ⟨h0 ▸ hh.1, Finset.mem_sigma.2 ⟨h0 ▸ hh.2.2.1, ?_⟩⟩
      have h3 := hh.2.2.2.2.1
      rcases hc with rfl | rfl
      · simpa [h0] using h3
      · simpa using h3
    · rw [hW] at hτ hτ'
      simp only [Finset.mem_coe, Finset.mem_filter] at hτ hτ'
      simp only [Sigma.mk.injEq, heq_eq_eq] at he
      funext q
      obtain rfl | rfl | rfl | rfl : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
      exacts [hτ.2.trans hτ'.2.symm, he.1, he.2.1, he.2.2]
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  exact (Finset.sum_le_card_nsmul _ _ (a * a * m) fun r _ => hWc r).trans (Nat.mul_le_mul_right _ hRc)

/-- A slow encounter in the sense of `SlowAt` is an event `mks_E`. -/
theorem mks_slow_E {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (w w' : Phase) (y um : ℝ) (K : ℕ)
    (hd : 0 < L.I.d) (hh : 0 < L.I.h) (hum : 0 ≤ um) (hab : L.I.a ≤ L.I.b)
    (hy : L.I.d ≤ y) (hK : ∃ e < K, L.I.d * 2 ^ e ≤ y ∧ y ≤ L.I.d * 2 ^ (e + 1))
    (hpr : L.I.pr F.E back w w' ≤ y) (hmax : max (y / L.I.h) ‖w.2 - w'.2‖ ≤ 2 * um * L.I.d / y) :
    mks_E F (L.I.from' back) L.I.a L.I.b L.I.h L.I.d um K w w' ∧ ‖w.2 - w'.2‖ ≤ 2 * um := by
  obtain ⟨e, he, h1, h2⟩ := hK
  have hy0 : 0 < y := hd.trans_le hy
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = L.I.d * 2 ^ e := ⟨_, rfl⟩
  have hz0 : 0 < z := by rw [hz]; positivity
  have hzy : z ≤ y := hz ▸ h1
  have hy2 : y ≤ 2 * z := by
    rw [hz]; exact h2.trans (le_of_eq (by rw [pow_succ]; ring))
  have hdz : L.I.d ≤ z := by rw [hz]; exact le_mul_of_one_le_right hd.le (one_le_pow₀ (by norm_num))
  have hv : ‖w.2 - w'.2‖ ≤ 2 * um * L.I.d / y := (le_max_right _ _).trans hmax
  have hvz : ‖w.2 - w'.2‖ ≤ 2 * um * L.I.d / z :=
    hv.trans (div_le_div_of_nonneg_left (by positivity) hz0 hzy)
  refine ⟨⟨⟨e, he⟩, ?_, ?_, ?_⟩, ?_⟩
  · change (L.I.d * 2 ^ e) ^ 2 ≤ 2 * um * L.I.d * L.I.h
    rw [← hz]
    have h3 : y / L.I.h ≤ 2 * um * L.I.d / y := (le_max_left _ _).trans hmax
    rw [div_le_div_iff₀ hh hy0] at h3
    have h4 := pow_le_pow_left₀ hz0.le hzy 2
    have e1 : y * y = y ^ 2 := by ring
    linarith
  · change ‖w.2 - w'.2‖ ≤ 2 * um * L.I.d / (L.I.d * 2 ^ e)
    rw [← hz]; exact hvz
  · change ∃ t ∈ Icc L.I.a L.I.b, ‖(F.E.φ t (L.I.from' back) w).1 - (F.E.φ t (L.I.from' back) w').1‖ ≤
      3 * (L.I.d * 2 ^ e)
    rw [← hz]
    obtain ⟨v, ⟨t, ht, rfl⟩, hv'⟩ := Real.lt_sInf_add_pos
      (s := (fun u => max (F.E.ε N) ‖(L.I.path F.E back u w).1 - (L.I.path F.E back u w').1‖) ''
        Icc L.I.a L.I.b) ((nonempty_Icc.2 hab).image _) hz0
    refine ⟨t, ht, ?_⟩
    have h5 : ‖(F.E.φ t (L.I.from' back) w).1 - (F.E.φ t (L.I.from' back) w').1‖ <
        L.I.pr F.E back w w' + z := (le_max_right _ _).trans_lt hv'
    linarith
  · refine hvz.trans ?_
    rw [div_le_iff₀ hz0]
    exact mul_le_mul_of_nonneg_left hdz (by positivity)

end ChaosF.Proofs
