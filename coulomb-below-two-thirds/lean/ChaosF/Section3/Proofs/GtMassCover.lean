module

public import ChaosF.Section3.Proofs.GtMassBox

/-! # Part F, Section 3: the ball bound and the mesh sums of the general one-mark test (File 2, part 2) -/

@[expose] public section

open MeasureTheory Set Classical
open scoped ENNReal

namespace ChaosF.Proofs

open ChaosF S3

/-- Two hits at a mesh point `tk` with launch velocities within `R`: their reference positions are
within `22 r` and their reference velocities within `(4 + 5 Cf) R`. -/
lemma gm_ball_pair (T pad Cf cf : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad Cf cf f)
    (φ : ℝ → ℝ → Phase → Phase) (hφ : ReferenceFlow T pad f φ) (t₀ : ℝ) (ht₀ : t₀ ∈ Icc 0 T)
    (z0 : Phase) (w0 : Pos) (R r tk : ℝ) (hR : 0 ≤ R) (hr : 0 ≤ r) (hrR : r ≤ R / 10)
    (htk0 : 0 ≤ tk) (htk1 : tk ≤ 1) (htkw : tk ≤ pad / 2) (hsmall : Cf * tk ^ 2 ≤ 1 / 4)
    (z ys : Phase)
    (hz : ‖(ref φ t₀ tk z).1 - (ref φ t₀ tk z0).1‖ ≤ 11 * r ∧ ‖z.2 - w0‖ ≤ R)
    (hys : ‖(ref φ t₀ tk ys).1 - (ref φ t₀ tk z0).1‖ ≤ 11 * r ∧ ‖ys.2 - w0‖ ≤ R) :
    ‖(ref φ t₀ tk z).1 - (ref φ t₀ tk ys).1‖ ≤ 22 * r ∧
      ‖(ref φ t₀ tk z).2 - (ref φ t₀ tk ys).2‖ ≤ (4 + 5 * Cf) * R := by
  have hpad : 0 < pad := hf.pad_pos
  have hCf : 0 ≤ Cf := hf.C_pos.le
  have hpos : ‖(ref φ t₀ tk z).1 - (ref φ t₀ tk ys).1‖ ≤ 22 * r := by
    have e : (ref φ t₀ tk z).1 - (ref φ t₀ tk ys).1 = ((ref φ t₀ tk z).1 - (ref φ t₀ tk z0).1)
        - ((ref φ t₀ tk ys).1 - (ref φ t₀ tk z0).1) := by abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    linarith [hz.1, hys.1]
  refine ⟨hpos, ?_⟩
  have ht₀p : t₀ ∈ paddedWindow T pad := by
    simpa using gm_win T pad t₀ 0 hpad ht₀ le_rfl (by linarith)
  have hwin : ∀ s ∈ Icc 0 tk, t₀ + s ∈ paddedWindow T pad := fun s hs =>
    gm_win T pad t₀ s hpad ht₀ hs.1 (by linarith [hs.2])
  have hb := gm_bootstrap Cf tk (2 * R) (22 * r) hCf htk0 hsmall
    (fun w => ref φ t₀ w z) (fun w => ref φ t₀ w ys) (fun s x => RepulsiveChaos.E f (t₀ + s) x)
    (fun s hs => sp_ref_deriv T pad f φ hφ t₀ s ht₀p (hwin s hs) z)
    (fun s hs => sp_ref_deriv T pad f φ hφ t₀ s ht₀p (hwin s hs) ys)
    (fun s hs x y => sp_E_lip T pad Cf cf f hf (t₀ + s) (hwin s hs) x y)
    (by
      show ‖(ref φ t₀ 0 z).2 - (ref φ t₀ 0 ys).2‖ ≤ 2 * R
      rw [gm_ref_zero T pad f φ hφ t₀ ht₀p, gm_ref_zero T pad f φ hφ t₀ ht₀p]
      have e : z.2 - ys.2 = (z.2 - w0) - (ys.2 - w0) := by abel
      rw [e]
      linarith [norm_sub_le (z.2 - w0) (ys.2 - w0), hz.2, hys.2])
    (by
      show ‖(ref φ t₀ tk z).1 - (ref φ t₀ tk ys).1‖ ≤ 22 * r
      exact hpos)
  have hb' : ‖(ref φ t₀ tk z).2 - (ref φ t₀ tk ys).2‖ ≤ 2 * (2 * R + Cf * tk * (22 * r)) := hb
  have hm : Cf * tk * (22 * r) ≤ 22 * Cf * (R / 10) := by
    have h1 : tk * r ≤ r := mul_le_of_le_one_left hr htk1
    have h2 : Cf * (tk * r) ≤ Cf * r := mul_le_mul_of_nonneg_left h1 hCf
    have h3 : Cf * r ≤ Cf * (R / 10) := mul_le_mul_of_nonneg_left hrR hCf
    nlinarith
  nlinarith [hb', hm]

/-- The ball box: the hits near a mesh point with launch velocities in the ball about `w0` lie in one
box of position radius `22 r` and velocity radius `(4 + 5 Cf) R`. -/
lemma gm_ball_box (T pad Cf cf : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad Cf cf f)
    (φ : ℝ → ℝ → Phase → Phase) (hφ : ReferenceFlow T pad f φ) (t₀ : ℝ) (ht₀ : t₀ ∈ Icc 0 T)
    (z0 : Phase) (w0 : Pos) (R r tk : ℝ) (hR : 0 ≤ R) (hr : 0 ≤ r) (hrR : r ≤ R / 10)
    (htk0 : 0 ≤ tk) (htk1 : tk ≤ 1) (htkw : tk ≤ pad / 2) (hsmall : Cf * tk ^ 2 ≤ 1 / 4) :
    CoulombCutoff.initialMeasure (f t₀)
        {y | ‖(ref φ t₀ tk y).1 - (ref φ t₀ tk z0).1‖ ≤ 11 * r ∧ ‖y.2 - w0‖ ≤ R}
      ≤ ENNReal.ofReal (gm_Cb Cf cf * ((22 * r) ^ 3 * (min 1 ((4 + 5 * Cf) * R)) ^ 3)) := by
  have hv : t₀ + tk ∈ Icc (-pad / 2) (T + pad / 2) :=
    ⟨by linarith [ht₀.1, hf.pad_pos], by linarith [ht₀.2, htkw]⟩
  by_cases hne : ∃ ys : Phase, ys ∈ {y | ‖(ref φ t₀ tk y).1 - (ref φ t₀ tk z0).1‖ ≤ 11 * r ∧ ‖y.2 - w0‖ ≤ R}
  · obtain ⟨ys, hys⟩ := hne
    have hsub : {y | ‖(ref φ t₀ tk y).1 - (ref φ t₀ tk z0).1‖ ≤ 11 * r ∧ ‖y.2 - w0‖ ≤ R} ⊆
        {z | ‖(ref φ t₀ tk z).1 - (ref φ t₀ tk ys).1‖ ≤ 22 * r ∧
          ‖(ref φ t₀ tk z).2 - (ref φ t₀ tk ys).2‖ ≤ (4 + 5 * Cf) * R} := by
      intro z hz
      exact gm_ball_pair T pad Cf cf f hf φ hφ t₀ ht₀ z0 w0 R r tk hR hr hrR htk0 htk1 htkw hsmall
        z ys hz hys
    refine (measure_mono hsub).trans ?_
    exact gm_box_min T pad Cf cf f hf φ hφ t₀ ht₀ tk hv ys (22 * r) ((4 + 5 * Cf) * R)
      (by linarith) (by nlinarith [hf.C_pos])
  · have hempty : {y | ‖(ref φ t₀ tk y).1 - (ref φ t₀ tk z0).1‖ ≤ 11 * r ∧ ‖y.2 - w0‖ ≤ R} = ∅ := by
      ext y
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hy => hne ⟨y, hy⟩
    rw [hempty, measure_empty]
    exact zero_le
lemma gm_mesh_range (s l δ : ℝ) (hl : 0 ≤ l) (hδ : 0 < δ) (k : ℕ) (hk : k ≤ ⌈l / δ⌉₊) :
    s + (k : ℝ) * δ ≤ s + l + δ := by
  have hk' : (k : ℝ) < l / δ + 1 :=
    lt_of_le_of_lt (by exact_mod_cast hk) (Nat.ceil_lt_add_one (div_nonneg hl hδ.le))
  have h := mul_lt_mul_of_pos_right hk' hδ
  rw [add_mul, div_mul_cancel₀ _ hδ.ne', one_mul] at h
  linarith

/-- A finite sum of equal terms. -/
lemma gm_sum_const (m : ℕ) (Y : ℝ) (hY : 0 ≤ Y) :
    ∑ _k ∈ Finset.range m, ENNReal.ofReal Y = ENNReal.ofReal ((m : ℝ) * Y) := by
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]

/-- The `gS` covering by the mesh, each box bounded by `gm_box_min`. -/
lemma gm_gS_sum (T pad Cf cf : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad Cf cf f)
    (φ : ℝ → ℝ → Phase → Phase) (hφ : ReferenceFlow T pad f φ) (H : ℝ) (hHp : H ≤ pad / 8)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Icc 0 T) (z0 : Phase) (s l B U V K δ : ℝ) (hs : 0 ≤ s) (hl : 0 ≤ l)
    (hsl : s + l ≤ 3 * H) (hB : 0 < B) (hBU : B ≤ U) (hV : 0 < V) (hrV : B / 10 ≤ V)
    (hKV : K * U ≤ 20 * V) (hδ : 0 < δ) (hδp : δ ≤ pad / 8) (hδ1 : δ * (21 * V) ≤ B / 10)
    (hδ2 : δ * (21 * max 1 Cf) ≤ 1) :
    CoulombCutoff.initialMeasure (f t₀) (gS φ t₀ ⟨z0, s, l, B, U⟩ K) ≤
      ∑ _k ∈ Finset.range (⌈l / δ⌉₊ + 1),
        ENNReal.ofReal (gm_Cb Cf cf * ((11 * (B / 10)) ^ 3 * (min 1 (21 * V)) ^ 3)) := by
  have hpad : 0 < pad := hf.pad_pos
  have hcov : gS φ t₀ ⟨z0, s, l, B, U⟩ K ⊆ ⋃ k ∈ Finset.range (⌈l / δ⌉₊ + 1),
      {y | ‖(ref φ t₀ (s + (k : ℝ) * δ) y).1 - (ref φ t₀ (s + (k : ℝ) * δ) z0).1‖ ≤ 11 * (B / 10) ∧
        ‖(ref φ t₀ (s + (k : ℝ) * δ) y).2 - (ref φ t₀ (s + (k : ℝ) * δ) z0).2‖ ≤ 21 * V} := by
    intro y hy
    obtain ⟨u, hu, h1, h2⟩ := hy
    have hu2 : ‖(ref φ t₀ u z0).2 - (ref φ t₀ u y).2‖ ≤ 20 * V :=
      h2.trans hKV
    obtain ⟨k, hk, -, b1, b2⟩ := gm_hit_mesh T pad Cf cf f hf φ hφ H hHp t₀ ht₀ z0 y s l B V δ u
      hs hl hsl hB hV hrV hδ hδp hδ1 hδ2 hu h1 hu2
    rw [norm_sub_rev] at b1 b2
    exact Set.mem_iUnion₂.2 ⟨k, Finset.mem_range.2 (Nat.lt_succ_of_le hk), b1, b2⟩
  refine (measure_mono hcov).trans ((measure_biUnion_finset_le _ _).trans
    (Finset.sum_le_sum fun k hk => ?_))
  have hk' : k ≤ ⌈l / δ⌉₊ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have hmr := gm_mesh_range s l δ hl hδ k hk'
  have hkn : 0 ≤ (k : ℝ) * δ := mul_nonneg (Nat.cast_nonneg k) hδ.le
  have hv : t₀ + (s + (k : ℝ) * δ) ∈ Icc (-pad / 2) (T + pad / 2) :=
    ⟨by linarith [ht₀.1, hs], by linarith [ht₀.2, hmr, hsl, hδp, hHp]⟩
  exact gm_box_min T pad Cf cf f hf φ hφ t₀ ht₀ _ hv z0 (11 * (B / 10)) (21 * V)
    (by linarith) (by linarith)

/-- The `gV` covering by the mesh, each box bounded by `gm_ball_box`. -/
lemma gm_gV_sum (T pad Cf cf : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad Cf cf f)
    (φ : ℝ → ℝ → Phase → Phase) (hφ : ReferenceFlow T pad f φ) (H : ℝ) (hHp : H ≤ pad / 8)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Icc 0 T) (z0 : Phase) (w0 : Pos) (R : ℝ) (s l B U V K δ : ℝ)
    (hs : 0 ≤ s) (hl : 0 ≤ l) (hsl : s + l ≤ 3 * H) (hB : 0 < B) (hBU : B ≤ U) (hBR : B ≤ R)
    (hR : 0 ≤ R) (hV : 0 < V) (hrV : B / 10 ≤ V) (hKV : K * U ≤ 20 * V) (hδ : 0 < δ)
    (hδp : δ ≤ pad / 8) (hδ1 : δ * (21 * V) ≤ B / 10) (hδ2 : δ * (21 * max 1 Cf) ≤ 1)
    (h3H1 : 3 * H + δ ≤ 1) (hsmall : Cf * (3 * H + δ) ^ 2 ≤ 1 / 4) :
    CoulombCutoff.initialMeasure (f t₀) (gV φ t₀ ⟨z0, s, l, B, U⟩ K w0 R) ≤
      ∑ _k ∈ Finset.range (⌈l / δ⌉₊ + 1),
        ENNReal.ofReal (gm_Cb Cf cf * ((22 * (B / 10)) ^ 3 * (min 1 ((4 + 5 * Cf) * R)) ^ 3)) := by
  have hpad : 0 < pad := hf.pad_pos
  have hCf : 0 ≤ Cf := hf.C_pos.le
  have hcov : gV φ t₀ ⟨z0, s, l, B, U⟩ K w0 R ⊆ ⋃ k ∈ Finset.range (⌈l / δ⌉₊ + 1),
      {y | ‖(ref φ t₀ (s + (k : ℝ) * δ) y).1 - (ref φ t₀ (s + (k : ℝ) * δ) z0).1‖ ≤ 11 * (B / 10) ∧
        ‖y.2 - w0‖ ≤ R} := by
    intro y hy
    obtain ⟨⟨u, hu, h1, h2⟩, hyR⟩ := hy
    have hu2 : ‖(ref φ t₀ u z0).2 - (ref φ t₀ u y).2‖ ≤ 20 * V := h2.trans hKV
    obtain ⟨k, hk, -, b1, -⟩ := gm_hit_mesh T pad Cf cf f hf φ hφ H hHp t₀ ht₀ z0 y s l B V δ u
      hs hl hsl hB hV hrV hδ hδp hδ1 hδ2 hu h1 hu2
    rw [norm_sub_rev] at b1
    exact Set.mem_iUnion₂.2 ⟨k, Finset.mem_range.2 (Nat.lt_succ_of_le hk), b1, hyR⟩
  refine (measure_mono hcov).trans ((measure_biUnion_finset_le _ _).trans
    (Finset.sum_le_sum fun k hk => ?_))
  have hk' : k ≤ ⌈l / δ⌉₊ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have hmr := gm_mesh_range s l δ hl hδ k hk'
  have hkn : 0 ≤ (k : ℝ) * δ := mul_nonneg (Nat.cast_nonneg k) hδ.le
  have htk0 : 0 ≤ s + (k : ℝ) * δ := by linarith
  have htk3 : s + (k : ℝ) * δ ≤ 3 * H + δ := by linarith
  have htkw : s + (k : ℝ) * δ ≤ pad / 2 := by linarith
  have hsk : Cf * (s + (k : ℝ) * δ) ^ 2 ≤ 1 / 4 :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ htk0 htk3 2) hCf) hsmall
  exact gm_ball_box T pad Cf cf f hf φ hφ t₀ ht₀ z0 w0 R (B / 10) _ hR (by linarith)
    (by linarith) htk0 (by linarith) htkw hsk

end ChaosF.Proofs

end
