module

public import ChaosF.Section3.Proofs.GvFlowFree
public import ChaosF.Section3.Proofs.GvTwoTime
public import ChaosF.Section3.Proofs.VisitTwo

/-! # Part F, Section 3: the hit bounds for near-free maps (JOB 3)

For near-free maps `G₁, G₂` (at scale `sc eH N`, time `0`), the volume of the set of `ζ` for which the
two images make a two-visit (`gt_hit₂`), or a velocity-and-visit (`gt_hit_vel`), is at most `C` times the mean.
The reference maps `ζ ↦ ref φ t₀ s (G ζ)` are near-free at scale `2 sc eH N` (`gh_ref_near`). -/

@[expose] public section

open MeasureTheory Set Classical Filter
open scoped ENNReal NNReal

namespace ChaosF.Proofs

open ChaosF S3 VisitTest

/-- The time-zero constant of a composition with a flow of constant `C₁`. -/
noncomputable def ghC (C₀ C₁ : ℝ) : ℝ := 5 * (C₀ + C₁ * (5 + C₀))

lemma ghC_nonneg {C₀ C₁ : ℝ} (h0 : 0 ≤ C₀) (h1 : 0 ≤ C₁) : 0 ≤ ghC C₀ C₁ := by
  unfold ghC; positivity

lemma ghC_ge {C₀ C₁ : ℝ} (h0 : 0 ≤ C₀) (h1 : 0 ≤ C₁) : C₀ ≤ ghC C₀ C₁ := by
  unfold ghC
  nlinarith [mul_nonneg h1 (add_nonneg (by norm_num : (0 : ℝ) ≤ 5) h0)]

/-- Near-freeness is monotone in the scale. -/
lemma gh_mono_H {H H' t C : ℝ} {G : Phase → Phase} (hC : 0 ≤ C) (hH : 0 ≤ H) (hHH : H ≤ H')
    (h : NearFree H t C G) : NearFree H' t C G := by
  intro z z'
  obtain ⟨h1, h2⟩ := h z z'
  have hn : 0 ≤ ‖z - z'‖ := norm_nonneg _
  refine ⟨h1.trans ?_, h2.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hH hHH 2) hC) hn
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hHH hC) hn

/-- Near-freeness is monotone in the constant. -/
lemma gh_mono_C {H t C C' : ℝ} {G : Phase → Phase} (hH : 0 ≤ H) (hCC : C ≤ C')
    (h : NearFree H t C G) : NearFree H t C' G := by
  intro z z'
  obtain ⟨h1, h2⟩ := h z z'
  have hn : 0 ≤ ‖z - z'‖ := norm_nonneg _
  refine ⟨h1.trans ?_, h2.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC (sq_nonneg H)) hn
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC hH) hn

/-- A large power of `N` eventually dominates a constant. -/
lemma gh_pow_large (c M : ℝ) (hc : 0 < c) : ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → M ≤ (N : ℝ) ^ c := by
  have h := (tendsto_rpow_atTop hc).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (h.eventually_ge_atTop M)
  exact ⟨N₁, fun N hN => hN₁ N hN⟩

/-- The reference maps composed with a near-free map are near-free, at the scale `H` of the flow. -/
lemma gh_ref_near (T pad Cf cf : ℝ) (hpad : 0 < pad) :
    ∃ C₁ H₀ : ℝ, 0 ≤ C₁ ∧ 0 < H₀ ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f →
      ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
      ∀ H : ℝ, 0 < H → H ≤ H₀ → H ≤ 1 → ∀ t₀ ∈ Icc 0 T, ∀ s ∈ Icc 0 (3 * H), ∀ C₀ : ℝ, 0 ≤ C₀ →
      ∀ G : Phase → Phase, NearFree H 0 C₀ G → NearFree H s (ghC C₀ C₁) (fun z => ref φ t₀ s (G z)) := by
  obtain ⟨C, H₀, hC, hH₀, hflow⟩ := gn_flow T pad Cf cf hpad
  refine ⟨C, H₀, hC.le, hH₀, ?_⟩
  intro f hf φ hφ H hH hHH hH1 t₀ ht₀ s hs C₀ hC₀ G hG
  have hfl := hflow f hf φ hφ H hH hHH t₀ ht₀ 0 ⟨le_refl _, by linarith⟩ s hs
  have hcomp := gn_comp H 0 (s - 0) C₀ C hH.le hH1 hC₀ hC.le (by rw [abs_zero]; linarith)
    (by rw [sub_zero, abs_of_nonneg hs.1]; linarith [hs.2]) G _ hG hfl
  have e : (fun z => ref φ t₀ s (G z)) = (fun z => φ (t₀ + s) (t₀ + 0) z) ∘ G := by
    funext z; simp [ref, add_zero]
  rw [e]
  have ht : (0 : ℝ) + (s - 0) = s := by ring
  rw [ht] at hcomp
  exact hcomp

/-- The two-visit event is symmetric in the two tests and their images. -/
lemma gh_hit2_swap (φ : ℝ → ℝ → Phase → Phase) (t₀ K D' : ℝ) (τ τ' : VisitTest) (z z' : Phase) :
    τ.Hit₂ φ t₀ K D' τ' z z' ↔ τ'.Hit₂ φ t₀ K D' τ z' z := by
  constructor
  · rintro ⟨u, u', h, h1, h2⟩
    exact ⟨u', u, by rw [abs_sub_comm]; exact h, h2, h1⟩
  · rintro ⟨u, u', h, h1, h2⟩
    exact ⟨u', u, by rw [abs_sub_comm]; exact h, h2, h1⟩

lemma gh_mean2_comm (D' : ℝ) (τ τ' : VisitTest) : τ.mean₂ D' τ' = τ'.mean₂ D' τ := by
  unfold VisitTest.mean₂; ring

lemma gh_eps_pos (pad H₀ C₂ : ℝ) (hpad : 0 < pad) (hH₀ : 0 < H₀) (hC₂ : 0 ≤ C₂) :
    0 < min (min (H₀ / 2) (pad / 8)) (min (1 / 42) (1 / (8 * (C₂ + 1)))) := by
  refine lt_min (lt_min (by linarith) (by linarith)) (lt_min (by norm_num) ?_)
  exact div_pos one_pos (by linarith)

/-- The consequences of `H ≤ eps` used in the estimates (`H = sc eH N`, scale `2H`). -/
lemma gh_H_facts (pad H₀ C₂ H : ℝ) (hpad : 0 < pad) (hH₀ : 0 < H₀) (hC₂ : 0 ≤ C₂) (hH : 0 < H)
    (hle : H ≤ min (min (H₀ / 2) (pad / 8)) (min (1 / 42) (1 / (8 * (C₂ + 1))))) :
    2 * H ≤ H₀ ∧ 2 * H ≤ 1 ∧ H ≤ 1 / 21 ∧ 4 * H ≤ pad / 2 ∧ C₂ * H ≤ 1 / 8 ∧
      3 * (2 * H) + C₂ * (2 * H) ^ 2 ≤ 1 / 2 ∧ C₂ * (2 * H) ≤ 1 / 2 := by
  have h1 : H ≤ H₀ / 2 := le_trans hle (le_trans (min_le_left _ _) (min_le_left _ _))
  have h2 : H ≤ pad / 8 := le_trans hle (le_trans (min_le_left _ _) (min_le_right _ _))
  have h3 : H ≤ 1 / 42 := le_trans hle (le_trans (min_le_right _ _) (min_le_left _ _))
  have h4 : H ≤ 1 / (8 * (C₂ + 1)) := le_trans hle (le_trans (min_le_right _ _) (min_le_right _ _))
  have h4' : H * (8 * (C₂ + 1)) ≤ 1 := by
    rw [le_div_iff₀ (by linarith)] at h4; linarith
  have hC8 : C₂ * H ≤ 1 / 8 := by nlinarith
  have h5 : 4 * H * (C₂ * H) ≤ 4 * H * (1 / 8) := mul_le_mul_of_nonneg_left hC8 (by linarith)
  have e1 : C₂ * (2 * H) ^ 2 = 4 * H * (C₂ * H) := by ring
  have e2 : C₂ * (2 * H) = 2 * (C₂ * H) := by ring
  refine ⟨by linarith, by linarith, by linarith, by linarith, hC8, ?_, by linarith⟩
  rw [e1]; linarith

lemma gh_c42 (K Cf : ℝ) (hK : 0 < K) (hCf : 0 < Cf) : vp_c K Cf ≤ 1 / 42 := by
  have h1 := vp_c_le_B K Cf
  have hm : (1 : ℝ) ≤ max 1 Cf := le_max_left _ _
  have hpos : 0 < 42 * max 1 Cf := by linarith
  rw [le_div_iff₀ hpos] at h1
  have hc := vp_c_pos K Cf hK hCf.le
  nlinarith [mul_nonneg hc.le (sub_nonneg.2 hm)]

lemma gh_sigma_le (K Cf : ℝ) (hK : 0 < K) (hCf : 0 < Cf) (τ : VisitTest) (hB : 0 < τ.B) (hU : 0 < τ.U)
    (hmesh : τ.B / τ.U ≤ τ.len) : vp_c K Cf * τ.B / τ.U ≤ τ.len := by
  have hc42 := gh_c42 K Cf hK hCf
  have hx0 : 0 ≤ τ.B / τ.U := div_nonneg hB.le hU.le
  rw [show vp_c K Cf * τ.B / τ.U = vp_c K Cf * (τ.B / τ.U) by ring]
  have hlen : 0 ≤ τ.len := le_trans hx0 hmesh
  calc vp_c K Cf * (τ.B / τ.U) ≤ (1 / 42) * (τ.B / τ.U) := mul_le_mul_of_nonneg_right hc42 hx0
    _ ≤ (1 / 42) * τ.len := mul_le_mul_of_nonneg_left hmesh (by norm_num)
    _ ≤ τ.len := by linarith

/-- **The velocity bound** (`gt_hit_vel`): one visit together with a velocity in a ball. -/
theorem gt_hit_vel (T pad Cf cf K C₀ : ℝ) (hK : 0 < K) (hC₀ : 0 ≤ C₀) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f → ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T, ∀ τ : VisitTest, τ.Ok φ t₀ N m →
      ∀ G₁ G₂ : Phase → Phase, NearFree (sc eH N) 0 C₀ G₁ → NearFree (sc eH N) 0 C₀ G₂ →
      ∀ (v : Pos) (R : ℝ), 0 < R →
        volume {ζ : Phase | ‖(G₁ ζ).2 - v‖ ≤ R ∧ ∃ u, τ.Hit φ t₀ K u (G₂ ζ)} ≤
          ENNReal.ofReal (C * (τ.len * τ.B ^ 2 * τ.U * R ^ 3)) := by
  obtain ⟨Cv, hCv0, hCv⟩ := gt_vel_pos
  by_cases hgood : 0 < pad ∧ 0 < Cf
  · obtain ⟨hpad, hCf⟩ := hgood
    obtain ⟨C₁, H₀, hC₁, hH₀, href⟩ := gh_ref_near T pad Cf cf hpad
    have hc0 : 0 < vp_c K Cf := vp_c_pos K Cf hK hCf.le
    have hC₂ : 0 ≤ ghC C₀ C₁ := ghC_nonneg hC₀ hC₁
    obtain ⟨N₀, hN₀⟩ := vp_sc_small _ (gh_eps_pos pad H₀ (ghC C₀ C₁) hpad hH₀ hC₂)
    refine ⟨24 * (Cv + 1) / vp_c K Cf, div_pos (by linarith) hc0, N₀, ?_⟩
    intro f hf φ hφ N hN hN2 t₀ ht₀ τ hτ G₁ G₂ hG₁ hG₂ v R hR
    obtain ⟨hpath, hs0, hslab, hmesh, hB, hU⟩ := vp_ok_data φ t₀ N m τ (by omega) hτ
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hH : 0 < sc eH N := by unfold sc; exact Real.rpow_pos_of_pos hNpos _
    obtain ⟨hH2H₀, hH2, hH1, hH4, hCH, hC3, hCH2⟩ :=
      gh_H_facts pad H₀ (ghC C₀ C₁) (sc eH N) hpad hH₀ hC₂ hH (hN₀ N hN)
    have hT : 0 < T := hf.T_pos
    have hlen : 0 < τ.len := lt_of_lt_of_le (div_pos hB hU) hmesh
    have hc42 := gh_c42 K Cf hK hCf
    have hσpos : 0 < vp_c K Cf * τ.B / τ.U := div_pos (mul_pos hc0 hB) hU
    have hσlen := gh_sigma_le K Cf hK hCf τ hB hU hmesh
    have hx : 1 ≤ τ.len / (vp_c K Cf * τ.B / τ.U) := (one_le_div hσpos).2 hσlen
    have hcard := vp_mesh_count _ hx
    have hcover : {ζ : Phase | ‖(G₁ ζ).2 - v‖ ≤ R ∧ ∃ u, τ.Hit φ t₀ K u (G₂ ζ)} ⊆
        ⋃ j ∈ Finset.range (⌈τ.len / (vp_c K Cf * τ.B / τ.U)⌉₊ + 1),
          {ζ : Phase | ‖(G₁ ζ).2 - v‖ ≤ R ∧
            ‖(ref φ t₀ (τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U)) (G₂ ζ)).1 -
              (τ.path (τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U))).1‖ ≤ 2 * τ.B} := by
      rintro ζ ⟨hv, u, hu⟩
      obtain ⟨j, hj, -, -, -, -, hb⟩ := vp_hit_grid T pad Cf cf f hf φ hφ t₀ ht₀ hpad hT
        (sc eH N) hH4 hH1 K hK τ hpath hB hU hs0 hslab hmesh (G₂ ζ) u hu
      exact mem_iUnion₂.2 ⟨j, hj, hv, hb.1⟩
    have hE : ∀ j ∈ Finset.range (⌈τ.len / (vp_c K Cf * τ.B / τ.U)⌉₊ + 1),
        volume {ζ : Phase | ‖(G₁ ζ).2 - v‖ ≤ R ∧
            ‖(ref φ t₀ (τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U)) (G₂ ζ)).1 -
              (τ.path (τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U))).1‖ ≤ 2 * τ.B} ≤
          ENNReal.ofReal (Cv * R ^ 3 * (2 * τ.B) ^ 3) := by
      intro j hj
      obtain ⟨hs0j, hs4j⟩ := vp_grid_in (sc eH N) τ K Cf hc0 hc42 hB hU hmesh hs0 hslab hH j hj
      have hnf1 : NearFree (2 * sc eH N) 0 (ghC C₀ C₁) G₁ :=
        gh_mono_C (by linarith) (ghC_ge hC₀ hC₁) (gh_mono_H hC₀ hH.le (by linarith) hG₁)
      have hnf2 : NearFree (2 * sc eH N) (τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U))
          (ghC C₀ C₁) (fun ζ => ref φ t₀ (τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U)) (G₂ ζ)) :=
        href f hf φ hφ (2 * sc eH N) (by linarith) hH2H₀ hH2 t₀ ht₀ _
          ⟨hs0j, by linarith⟩ C₀ hC₀ G₂ (gh_mono_H hC₀ hH.le (by linarith) hG₂)
      have hab : |τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U)| ≤ 3 * (2 * sc eH N) := by
        rw [abs_of_nonneg hs0j]; linarith
      exact hCv G₁ _ (2 * sc eH N) (ghC C₀ C₁) 0 _ (ghC_nonneg hC₀ hC₁) (by linarith) hnf1 hnf2
        hab hC3 hCH2 v (τ.path (τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U))).1 R (2 * τ.B) hR.le
        (by linarith)
    have hY : 0 ≤ Cv * R ^ 3 * (2 * τ.B) ^ 3 :=
      mul_nonneg (mul_nonneg hCv0 (pow_nonneg hR.le 3)) (pow_nonneg (by linarith) 3)
    have hX : 0 ≤ τ.len * τ.B ^ 2 * τ.U * R ^ 3 :=
      mul_nonneg (mul_nonneg (mul_nonneg hlen.le (sq_nonneg _)) hU.le) (pow_nonneg hR.le 3)
    have key : 3 * (τ.len / (vp_c K Cf * τ.B / τ.U)) * (Cv * R ^ 3 * (2 * τ.B) ^ 3) =
        24 * Cv / vp_c K Cf * (τ.len * τ.B ^ 2 * τ.U * R ^ 3) := by
      field_simp
      ring
    have hC' : 24 * Cv / vp_c K Cf ≤ 24 * (Cv + 1) / vp_c K Cf :=
      div_le_div_of_nonneg_right (by linarith) hc0.le
    have hfin : ((⌈τ.len / (vp_c K Cf * τ.B / τ.U)⌉₊ + 1 : ℕ) : ℝ) * (Cv * R ^ 3 * (2 * τ.B) ^ 3) ≤
        24 * (Cv + 1) / vp_c K Cf * (τ.len * τ.B ^ 2 * τ.U * R ^ 3) := by
      calc ((⌈τ.len / (vp_c K Cf * τ.B / τ.U)⌉₊ + 1 : ℕ) : ℝ) * (Cv * R ^ 3 * (2 * τ.B) ^ 3)
          ≤ 3 * (τ.len / (vp_c K Cf * τ.B / τ.U)) * (Cv * R ^ 3 * (2 * τ.B) ^ 3) :=
            mul_le_mul_of_nonneg_right hcard hY
        _ = 24 * Cv / vp_c K Cf * (τ.len * τ.B ^ 2 * τ.U * R ^ 3) := key
        _ ≤ 24 * (Cv + 1) / vp_c K Cf * (τ.len * τ.B ^ 2 * τ.U * R ^ 3) :=
            mul_le_mul_of_nonneg_right hC' hX
    calc volume {ζ : Phase | ‖(G₁ ζ).2 - v‖ ≤ R ∧ ∃ u, τ.Hit φ t₀ K u (G₂ ζ)}
        ≤ ∑ j ∈ Finset.range (⌈τ.len / (vp_c K Cf * τ.B / τ.U)⌉₊ + 1),
            volume {ζ : Phase | ‖(G₁ ζ).2 - v‖ ≤ R ∧
              ‖(ref φ t₀ (τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U)) (G₂ ζ)).1 -
                (τ.path (τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U))).1‖ ≤ 2 * τ.B} :=
          (measure_mono hcover).trans (measure_biUnion_finset_le _ _)
      _ ≤ ∑ j ∈ Finset.range (⌈τ.len / (vp_c K Cf * τ.B / τ.U)⌉₊ + 1),
            ENNReal.ofReal (Cv * R ^ 3 * (2 * τ.B) ^ 3) := Finset.sum_le_sum hE
      _ = ((⌈τ.len / (vp_c K Cf * τ.B / τ.U)⌉₊ + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Cv * R ^ 3 * (2 * τ.B) ^ 3) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ENNReal.ofReal (((⌈τ.len / (vp_c K Cf * τ.B / τ.U)⌉₊ + 1 : ℕ) : ℝ) * (Cv * R ^ 3 * (2 * τ.B) ^ 3)) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (24 * (Cv + 1) / vp_c K Cf * (τ.len * τ.B ^ 2 * τ.U * R ^ 3)) :=
          ENNReal.ofReal_le_ofReal hfin
  · exact ⟨1, one_pos, 0, fun f hf => absurd ⟨hf.pad_pos, hf.C_pos⟩ hgood⟩

/-- **The two-visit bound** (`gt_hit₂`): for two tests and two near-free images, the volume of the set of
`ζ` with a two-visit at separation `D'` is at most `C` times `mean₂`. -/
theorem gt_hit₂ (T pad Cf cf K c₁ C₀ : ℝ) (hK : 0 < K) (hc₁ : 0 < c₁) (hC₀ : 0 ≤ C₀) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f → ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T, ∀ τ τ' : VisitTest, τ.Ok φ t₀ N m → τ'.Ok φ t₀ N m →
      ∀ D' : ℝ, sc (2 * eH) N * (N : ℝ) ^ c₁ ≤ D' → ∀ G₁ G₂ : Phase → Phase,
        NearFree (sc eH N) 0 C₀ G₁ → NearFree (sc eH N) 0 C₀ G₂ →
        volume {ζ : Phase | τ.Hit₂ φ t₀ K D' τ' (G₁ ζ) (G₂ ζ)} ≤ ENNReal.ofReal (C * τ.mean₂ D' τ') := by
  obtain ⟨Cp, hCp0, hCp⟩ := gt_pos_pos
  obtain ⟨Cv, hCv0, hCv⟩ := gt_vel_pos
  by_cases hgood : 0 < pad ∧ 0 < Cf
  · obtain ⟨hpad, hCf⟩ := hgood
    obtain ⟨C₁, H₀, hC₁, hH₀, href⟩ := gh_ref_near T pad Cf cf hpad
    have hc0 : 0 < vp_c K Cf := vp_c_pos K Cf hK hCf.le
    have hc42 : vp_c K Cf ≤ 1 / 42 := gh_c42 K Cf hK hCf
    have hC₂ : 0 ≤ ghC C₀ C₁ := ghC_nonneg hC₀ hC₁
    obtain ⟨N₀, hN₀⟩ := vp_sc_small _ (gh_eps_pos pad H₀ (ghC C₀ C₁) hpad hH₀ hC₂)
    obtain ⟨N₁, hN₁⟩ := gh_pow_large c₁ (800 * ghC C₀ C₁) hc₁
    have hCa0 : 0 ≤ 4608 * Cp / vp_c K Cf ^ 2 := div_nonneg (by linarith) (sq_nonneg _)
    have hCb0 : 0 ≤ 4608 * (8 * Cv * (K + 1) ^ 3) * vp_c K Cf :=
      mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) hCv0)
        (pow_nonneg (by linarith) 3))) hc0.le
    refine ⟨4608 * Cp / vp_c K Cf ^ 2 + 4608 * (8 * Cv * (K + 1) ^ 3) * vp_c K Cf + 1, by linarith,
      N₀ + N₁, ?_⟩
    intro f hf φ hφ N hN hN2 t₀ ht₀ τ τ' hτ hτ' D' hD' G₁ G₂ hG₁ hG₂
    have hN0 : N₀ ≤ N := by omega
    have hN1 : N₁ ≤ N := by omega
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hT : 0 < T := hf.T_pos
    have hH : 0 < sc eH N := by unfold sc; exact Real.rpow_pos_of_pos hNpos _
    obtain ⟨hH2H₀, hH2, hH1, hH4, hCH, hC3, hCH2⟩ :=
      gh_H_facts pad H₀ (ghC C₀ C₁) (sc eH N) hpad hH₀ hC₂ hH (hN₀ N hN0)
    have hsc2 : sc (2 * eH) N = sc eH N ^ 2 := by
      unfold sc; rw [show 2 * eH = eH * 2 by ring, Real.rpow_mul hNpos.le, Real.rpow_two]
    have hD2 : 800 * ghC C₀ C₁ * sc eH N ^ 2 ≤ D' := by
      calc 800 * ghC C₀ C₁ * sc eH N ^ 2 ≤ (N : ℝ) ^ c₁ * sc eH N ^ 2 :=
            mul_le_mul_of_nonneg_right (hN₁ N hN1) (sq_nonneg _)
        _ = sc (2 * eH) N * (N : ℝ) ^ c₁ := by rw [hsc2]; ring
        _ ≤ D' := hD'
    have hDpos : 0 < D' := lt_of_lt_of_le
      (mul_pos (by rw [hsc2]; exact pow_pos hH 2) (Real.rpow_pos_of_pos hNpos _)) hD'
    have hD100 : 100 * ghC C₀ C₁ * (2 * sc eH N) ^ 2 ≤ D' / 2 := by
      have e : 100 * ghC C₀ C₁ * (2 * sc eH N) ^ 2 = 400 * (ghC C₀ C₁ * sc eH N ^ 2) := by ring
      rw [e]; linarith
    have hnfG : ∀ G : Phase → Phase, NearFree (sc eH N) 0 C₀ G → ∀ s ∈ Icc 0 (4 * sc eH N),
        NearFree (2 * sc eH N) s (ghC C₀ C₁) (fun ζ => ref φ t₀ s (G ζ)) := by
      intro G hG s hs
      exact href f hf φ hφ (2 * sc eH N) (by linarith) hH2H₀ hH2 t₀ ht₀ s
        ⟨hs.1, by linarith [hs.2]⟩ C₀ hC₀ G (gh_mono_H hC₀ hH.le (by linarith) hG)
    have hfac : ∀ s ∈ Icc 0 (4 * sc eH N), |s| ≤ 3 * (2 * sc eH N) := fun s hs => by
      rw [abs_of_nonneg hs.1]; linarith [hs.2]
    have hmeanNN : ∀ τ τ' : VisitTest, τ.Ok φ t₀ N m → τ'.Ok φ t₀ N m → 0 ≤ τ.mean₂ D' τ' := by
      intro τ τ' hτ hτ'
      obtain ⟨-, -, -, hmesh, hB, hU⟩ := vp_ok_data φ t₀ N m τ (by omega) hτ
      obtain ⟨-, -, -, hmesh', hB', hU'⟩ := vp_ok_data φ t₀ N m τ' (by omega) hτ'
      exact vp_mean2_nonneg D' hDpos τ τ' (le_trans (div_nonneg hB.le hU.le) hmesh)
        (le_trans (div_nonneg hB'.le hU'.le) hmesh') hU.le hU'.le
    -- case (b): the first test has the large grid step
    have caseB : ∀ τ τ' : VisitTest, τ.Ok φ t₀ N m → τ'.Ok φ t₀ N m → D' / 8 < vp_c K Cf * τ.B / τ.U →
        ∀ G₁ G₂ : Phase → Phase, NearFree (sc eH N) 0 C₀ G₁ → NearFree (sc eH N) 0 C₀ G₂ →
        volume {ζ : Phase | τ.Hit₂ φ t₀ K D' τ' (G₁ ζ) (G₂ ζ)} ≤
          ENNReal.ofReal (4608 * (8 * Cv * (K + 1) ^ 3) * vp_c K Cf * τ.mean₂ D' τ') := by
      intro τ τ' hτ hτ' hσ G₁ G₂ hG₁ hG₂
      obtain ⟨hpath, hs0, hslab, hmesh, hB, hU⟩ := vp_ok_data φ t₀ N m τ (by omega) hτ
      obtain ⟨hpath', hs0', hslab', hmesh', hB', hU'⟩ := vp_ok_data φ t₀ N m τ' (by omega) hτ'
      have hlen : 0 < τ.len := lt_of_lt_of_le (div_pos hB hU) hmesh
      have hlen' : 0 < τ'.len := lt_of_lt_of_le (div_pos hB' hU') hmesh'
      have hσpos : 0 < vp_c K Cf * τ.B / τ.U := div_pos (mul_pos hc0 hB) hU
      have hσpos' : 0 < vp_c K Cf * τ'.B / τ'.U := div_pos (mul_pos hc0 hB') hU'
      have hx : 1 ≤ τ.len / (vp_c K Cf * τ.B / τ.U) :=
        (one_le_div hσpos).2 (gh_sigma_le K Cf hK hCf τ hB hU hmesh)
      have hx' : 1 ≤ τ'.len / (vp_c K Cf * τ'.B / τ'.U) :=
        (one_le_div hσpos').2 (gh_sigma_le K Cf hK hCf τ' hB' hU' hmesh')
      have hcnt := vp_cnt _ _ hx hx'
      have hcover : {ζ : Phase | τ.Hit₂ φ t₀ K D' τ' (G₁ ζ) (G₂ ζ)} ⊆
          ⋃ j ∈ Finset.range (⌈τ.len / (vp_c K Cf * τ.B / τ.U)⌉₊ + 1),
            ⋃ k ∈ Finset.range (⌈τ'.len / (vp_c K Cf * τ'.B / τ'.U)⌉₊ + 1),
              {ζ : Phase | ‖(ref φ t₀ (τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U)) (G₁ ζ)).2 -
                  (τ.path (τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U))).2‖ ≤ (K + 1) * τ.U ∧
                ‖(ref φ t₀ (τ'.start + (k : ℝ) * (vp_c K Cf * τ'.B / τ'.U)) (G₂ ζ)).1 -
                  (τ'.path (τ'.start + (k : ℝ) * (vp_c K Cf * τ'.B / τ'.U))).1‖ ≤ 2 * τ'.B} := by
        rintro ζ ⟨u, u', -, hu, hu'⟩
        obtain ⟨j, hj, -, -, -, -, hb⟩ := vp_hit_grid T pad Cf cf f hf φ hφ t₀ ht₀ hpad hT
          (sc eH N) hH4 hH1 K hK τ hpath hB hU hs0 hslab hmesh (G₁ ζ) u hu
        obtain ⟨k, hk, -, -, -, -, hb'⟩ := vp_hit_grid T pad Cf cf f hf φ hφ t₀ ht₀ hpad hT
          (sc eH N) hH4 hH1 K hK τ' hpath' hB' hU' hs0' hslab' hmesh' (G₂ ζ) u' hu'
        exact mem_iUnion₂.2 ⟨j, hj, mem_iUnion₂.2 ⟨k, hk, ⟨hb.2, hb'.1⟩⟩⟩
      have hE : ∀ j ∈ Finset.range (⌈τ.len / (vp_c K Cf * τ.B / τ.U)⌉₊ + 1),
          ∀ k ∈ Finset.range (⌈τ'.len / (vp_c K Cf * τ'.B / τ'.U)⌉₊ + 1),
          volume {ζ : Phase | ‖(ref φ t₀ (τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U)) (G₁ ζ)).2 -
                  (τ.path (τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U))).2‖ ≤ (K + 1) * τ.U ∧
                ‖(ref φ t₀ (τ'.start + (k : ℝ) * (vp_c K Cf * τ'.B / τ'.U)) (G₂ ζ)).1 -
                  (τ'.path (τ'.start + (k : ℝ) * (vp_c K Cf * τ'.B / τ'.U))).1‖ ≤ 2 * τ'.B} ≤
            ENNReal.ofReal (Cv * ((K + 1) * τ.U) ^ 3 * (2 * τ'.B) ^ 3) := by
        intro j hj k hk
        obtain ⟨hs0j, hs4j⟩ := vp_grid_in (sc eH N) τ K Cf hc0 hc42 hB hU hmesh hs0 hslab hH j hj
        obtain ⟨hs0k, hs4k⟩ := vp_grid_in (sc eH N) τ' K Cf hc0 hc42 hB' hU' hmesh' hs0' hslab' hH k hk
        exact hCv (fun ζ => ref φ t₀ (τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U)) (G₁ ζ))
          (fun ζ => ref φ t₀ (τ'.start + (k : ℝ) * (vp_c K Cf * τ'.B / τ'.U)) (G₂ ζ))
          (2 * sc eH N) (ghC C₀ C₁) _ _ (ghC_nonneg hC₀ hC₁) (by linarith)
          (hnfG G₁ hG₁ _ ⟨hs0j, hs4j⟩) (hnfG G₂ hG₂ _ ⟨hs0k, hs4k⟩)
          (hfac _ ⟨hs0k, hs4k⟩) hC3 hCH2 (τ.path (τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U))).2
          (τ'.path (τ'.start + (k : ℝ) * (vp_c K Cf * τ'.B / τ'.U))).1 ((K + 1) * τ.U) (2 * τ'.B)
          (mul_nonneg (by linarith) hU.le) (by linarith)
      have hsum := vp_sum_cover _ _ _ _ volume _ hcover hE
      have hX0 : 0 ≤ Cv * ((K + 1) * τ.U) ^ 3 * (2 * τ'.B) ^ 3 :=
        mul_nonneg (mul_nonneg hCv0 (pow_nonneg (mul_nonneg (by linarith) hU.le) 3))
          (pow_nonneg (by linarith) 3)
      have eX : Cv * ((K + 1) * τ.U) ^ 3 * (2 * τ'.B) ^ 3 = 8 * Cv * (K + 1) ^ 3 * τ.U ^ 3 * τ'.B ^ 3 := by
        ring
      have hreal := vp_real_b (vp_c K Cf) τ.B τ.U τ'.B τ'.U τ.len τ'.len D' (8 * Cv * (K + 1) ^ 3)
        hc0 hB hU hB' hU' hDpos (mul_nonneg (mul_nonneg (by norm_num) hCv0) (pow_nonneg (by linarith) 3))
        hlen.le hlen'.le hσ
      refine hsum.trans ?_
      rw [Finset.card_range, Finset.card_range]
      calc (((⌈τ.len / (vp_c K Cf * τ.B / τ.U)⌉₊ + 1) * (⌈τ'.len / (vp_c K Cf * τ'.B / τ'.U)⌉₊ + 1) : ℕ) : ℝ≥0∞)
            * ENNReal.ofReal (Cv * ((K + 1) * τ.U) ^ 3 * (2 * τ'.B) ^ 3)
          = ENNReal.ofReal ((((⌈τ.len / (vp_c K Cf * τ.B / τ.U)⌉₊ + 1) * (⌈τ'.len / (vp_c K Cf * τ'.B / τ'.U)⌉₊ + 1) : ℕ) : ℝ) *
              (Cv * ((K + 1) * τ.U) ^ 3 * (2 * τ'.B) ^ 3)) := by
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal (4608 * (8 * Cv * (K + 1) ^ 3) * vp_c K Cf * τ.mean₂ D' τ') := by
            apply ENNReal.ofReal_le_ofReal
            calc ((((⌈τ.len / (vp_c K Cf * τ.B / τ.U)⌉₊ + 1) * (⌈τ'.len / (vp_c K Cf * τ'.B / τ'.U)⌉₊ + 1) : ℕ) : ℝ)) *
                  (Cv * ((K + 1) * τ.U) ^ 3 * (2 * τ'.B) ^ 3)
                ≤ (9 * (τ.len / (vp_c K Cf * τ.B / τ.U)) * (τ'.len / (vp_c K Cf * τ'.B / τ'.U))) *
                  (Cv * ((K + 1) * τ.U) ^ 3 * (2 * τ'.B) ^ 3) :=
                  mul_le_mul_of_nonneg_right hcnt hX0
              _ = 9 * (τ.len / (vp_c K Cf * τ.B / τ.U)) * (τ'.len / (vp_c K Cf * τ'.B / τ'.U)) *
                  (8 * Cv * (K + 1) ^ 3 * τ.U ^ 3 * τ'.B ^ 3) := by rw [eX]
              _ ≤ 4608 * (8 * Cv * (K + 1) ^ 3) * vp_c K Cf *
                  (τ.len * τ'.len * τ.U * τ'.U * τ.B ^ 2 * τ'.B ^ 2 / D' ^ 3) := hreal
              _ = 4608 * (8 * Cv * (K + 1) ^ 3) * vp_c K Cf * τ.mean₂ D' τ' := by
                  unfold VisitTest.mean₂; ring
  -- case (a): both grid steps are at most `D'/8`
    have caseA : ∀ τ τ' : VisitTest, τ.Ok φ t₀ N m → τ'.Ok φ t₀ N m →
        vp_c K Cf * τ.B / τ.U ≤ D' / 8 → vp_c K Cf * τ'.B / τ'.U ≤ D' / 8 →
        ∀ G₁ G₂ : Phase → Phase, NearFree (sc eH N) 0 C₀ G₁ → NearFree (sc eH N) 0 C₀ G₂ →
        volume {ζ : Phase | τ.Hit₂ φ t₀ K D' τ' (G₁ ζ) (G₂ ζ)} ≤
          ENNReal.ofReal (4608 * Cp / vp_c K Cf ^ 2 * τ.mean₂ D' τ') := by
      intro τ τ' hτ hτ' hσ hσ' G₁ G₂ hG₁ hG₂
      obtain ⟨hpath, hs0, hslab, hmesh, hB, hU⟩ := vp_ok_data φ t₀ N m τ (by omega) hτ
      obtain ⟨hpath', hs0', hslab', hmesh', hB', hU'⟩ := vp_ok_data φ t₀ N m τ' (by omega) hτ'
      have hlen : 0 < τ.len := lt_of_lt_of_le (div_pos hB hU) hmesh
      have hlen' : 0 < τ'.len := lt_of_lt_of_le (div_pos hB' hU') hmesh'
      have hσpos : 0 < vp_c K Cf * τ.B / τ.U := div_pos (mul_pos hc0 hB) hU
      have hσpos' : 0 < vp_c K Cf * τ'.B / τ'.U := div_pos (mul_pos hc0 hB') hU'
      have hx : 1 ≤ τ.len / (vp_c K Cf * τ.B / τ.U) :=
        (one_le_div hσpos).2 (gh_sigma_le K Cf hK hCf τ hB hU hmesh)
      have hx' : 1 ≤ τ'.len / (vp_c K Cf * τ'.B / τ'.U) :=
        (one_le_div hσpos').2 (gh_sigma_le K Cf hK hCf τ' hB' hU' hmesh')
      have hcnt := vp_cnt _ _ hx hx'
      have hcover : {ζ : Phase | τ.Hit₂ φ t₀ K D' τ' (G₁ ζ) (G₂ ζ)} ⊆
          ⋃ j ∈ Finset.range (⌈τ.len / (vp_c K Cf * τ.B / τ.U)⌉₊ + 1),
            ⋃ k ∈ Finset.range (⌈τ'.len / (vp_c K Cf * τ'.B / τ'.U)⌉₊ + 1),
              (if D' / 2 ≤ |(τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U)) -
                  (τ'.start + (k : ℝ) * (vp_c K Cf * τ'.B / τ'.U))|
                then {ζ : Phase | ‖(ref φ t₀ (τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U)) (G₁ ζ)).1 -
                      (τ.path (τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U))).1‖ ≤ 2 * τ.B ∧
                    ‖(ref φ t₀ (τ'.start + (k : ℝ) * (vp_c K Cf * τ'.B / τ'.U)) (G₂ ζ)).1 -
                      (τ'.path (τ'.start + (k : ℝ) * (vp_c K Cf * τ'.B / τ'.U))).1‖ ≤ 2 * τ'.B}
                else ∅) := by
        rintro ζ ⟨u, u', hD2, hu, hu'⟩
        obtain ⟨j, hj, hs0j, hs4j, huj, hjσ, hb⟩ := vp_hit_grid T pad Cf cf f hf φ hφ t₀ ht₀ hpad hT
          (sc eH N) hH4 hH1 K hK τ hpath hB hU hs0 hslab hmesh (G₁ ζ) u hu
        obtain ⟨k, hk, hs0k, hs4k, hu'k, hkσ, hb'⟩ := vp_hit_grid T pad Cf cf f hf φ hφ t₀ ht₀ hpad hT
          (sc eH N) hH4 hH1 K hK τ' hpath' hB' hU' hs0' hslab' hmesh' (G₂ ζ) u' hu'
        refine mem_iUnion₂.2 ⟨j, hj, mem_iUnion₂.2 ⟨k, hk, ?_⟩⟩
        have hdist : D' / 2 ≤ |(τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U)) -
            (τ'.start + (k : ℝ) * (vp_c K Cf * τ'.B / τ'.U))| := by
          rcases le_abs'.1 hD2 with h | h
          · apply le_abs.2; right; linarith
          · apply le_abs.2; left; linarith
        rw [if_pos hdist]
        exact ⟨hb.1, hb'.1⟩
      have hXa0 : 0 ≤ Cp * (2 * τ.B) ^ 3 * (2 * τ'.B) ^ 3 / (D' / 2) ^ 3 :=
        div_nonneg (mul_nonneg (mul_nonneg hCp0 (pow_nonneg (by linarith) 3))
          (pow_nonneg (by linarith) 3)) (pow_nonneg (by linarith) 3)
      have hE : ∀ j ∈ Finset.range (⌈τ.len / (vp_c K Cf * τ.B / τ.U)⌉₊ + 1),
          ∀ k ∈ Finset.range (⌈τ'.len / (vp_c K Cf * τ'.B / τ'.U)⌉₊ + 1),
          volume (if D' / 2 ≤ |(τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U)) -
                  (τ'.start + (k : ℝ) * (vp_c K Cf * τ'.B / τ'.U))|
                then {ζ : Phase | ‖(ref φ t₀ (τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U)) (G₁ ζ)).1 -
                      (τ.path (τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U))).1‖ ≤ 2 * τ.B ∧
                    ‖(ref φ t₀ (τ'.start + (k : ℝ) * (vp_c K Cf * τ'.B / τ'.U)) (G₂ ζ)).1 -
                      (τ'.path (τ'.start + (k : ℝ) * (vp_c K Cf * τ'.B / τ'.U))).1‖ ≤ 2 * τ'.B}
                else ∅) ≤
            ENNReal.ofReal (Cp * (2 * τ.B) ^ 3 * (2 * τ'.B) ^ 3 / (D' / 2) ^ 3) := by
        intro j hj k hk
        by_cases hsep : D' / 2 ≤ |(τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U)) -
            (τ'.start + (k : ℝ) * (vp_c K Cf * τ'.B / τ'.U))|
        · rw [if_pos hsep]
          obtain ⟨hs0j, hs4j⟩ := vp_grid_in (sc eH N) τ K Cf hc0 hc42 hB hU hmesh hs0 hslab hH j hj
          obtain ⟨hs0k, hs4k⟩ := vp_grid_in (sc eH N) τ' K Cf hc0 hc42 hB' hU' hmesh' hs0' hslab' hH k hk
          have key := hCp (fun ζ => ref φ t₀ (τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U)) (G₁ ζ))
            (fun ζ => ref φ t₀ (τ'.start + (k : ℝ) * (vp_c K Cf * τ'.B / τ'.U)) (G₂ ζ))
            (2 * sc eH N) (ghC C₀ C₁) (D' / 2) _ _ (ghC_nonneg hC₀ hC₁) (by linarith)
            (hnfG G₁ hG₁ _ ⟨hs0j, hs4j⟩) (hnfG G₂ hG₂ _ ⟨hs0k, hs4k⟩)
            (hfac _ ⟨hs0j, hs4j⟩) (hfac _ ⟨hs0k, hs4k⟩) hC3 hD100 hsep (by linarith)
            (τ.path (τ.start + (j : ℝ) * (vp_c K Cf * τ.B / τ.U))).1
            (τ'.path (τ'.start + (k : ℝ) * (vp_c K Cf * τ'.B / τ'.U))).1 (2 * τ.B) (2 * τ'.B)
            (by linarith) (by linarith)
          refine key.trans (ENNReal.ofReal_le_ofReal ?_)
          exact div_le_div_of_nonneg_left
            (mul_nonneg (mul_nonneg hCp0 (pow_nonneg (by linarith) 3)) (pow_nonneg (by linarith) 3))
            (pow_pos (by linarith) 3) (pow_le_pow_left₀ (by linarith) hsep 3)
        · rw [if_neg hsep, measure_empty]; exact zero_le
      have hsum := vp_sum_cover _ _ _ _ volume _ hcover hE
      refine hsum.trans ?_
      rw [Finset.card_range, Finset.card_range]
      have hc0' := hc0.ne'
      have hB0 := hB.ne'
      have hU0 := hU.ne'
      have hB0' := hB'.ne'
      have hU0' := hU'.ne'
      have hD0 := hDpos.ne'
      calc (((⌈τ.len / (vp_c K Cf * τ.B / τ.U)⌉₊ + 1) * (⌈τ'.len / (vp_c K Cf * τ'.B / τ'.U)⌉₊ + 1) : ℕ) : ℝ≥0∞)
            * ENNReal.ofReal (Cp * (2 * τ.B) ^ 3 * (2 * τ'.B) ^ 3 / (D' / 2) ^ 3)
          = ENNReal.ofReal ((((⌈τ.len / (vp_c K Cf * τ.B / τ.U)⌉₊ + 1) * (⌈τ'.len / (vp_c K Cf * τ'.B / τ'.U)⌉₊ + 1) : ℕ) : ℝ) *
              (Cp * (2 * τ.B) ^ 3 * (2 * τ'.B) ^ 3 / (D' / 2) ^ 3)) := by
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal (4608 * Cp / vp_c K Cf ^ 2 * τ.mean₂ D' τ') := by
            apply ENNReal.ofReal_le_ofReal
            calc ((((⌈τ.len / (vp_c K Cf * τ.B / τ.U)⌉₊ + 1) * (⌈τ'.len / (vp_c K Cf * τ'.B / τ'.U)⌉₊ + 1) : ℕ) : ℝ)) *
                  (Cp * (2 * τ.B) ^ 3 * (2 * τ'.B) ^ 3 / (D' / 2) ^ 3)
                ≤ (9 * (τ.len / (vp_c K Cf * τ.B / τ.U)) * (τ'.len / (vp_c K Cf * τ'.B / τ'.U))) *
                  (Cp * (2 * τ.B) ^ 3 * (2 * τ'.B) ^ 3 / (D' / 2) ^ 3) :=
                  mul_le_mul_of_nonneg_right hcnt hXa0
              _ = 4608 * Cp / vp_c K Cf ^ 2 * τ.mean₂ D' τ' := by
                  unfold VisitTest.mean₂
                  field_simp
                  ring
    -- dispatch on the sizes of the two grid steps
    by_cases hA : vp_c K Cf * τ.B / τ.U ≤ D' / 8 ∧ vp_c K Cf * τ'.B / τ'.U ≤ D' / 8
    · obtain ⟨hA1, hA2⟩ := hA
      refine (caseA τ τ' hτ hτ' hA1 hA2 G₁ G₂ hG₁ hG₂).trans (ENNReal.ofReal_le_ofReal ?_)
      have hm := hmeanNN τ τ' hτ hτ'
      have h := mul_nonneg (show (0 : ℝ) ≤ 4608 * (8 * Cv * (K + 1) ^ 3) * vp_c K Cf + 1 by linarith) hm
      nlinarith
    · by_cases hBτ : D' / 8 < vp_c K Cf * τ.B / τ.U
      · refine (caseB τ τ' hτ hτ' hBτ G₁ G₂ hG₁ hG₂).trans (ENNReal.ofReal_le_ofReal ?_)
        have hm := hmeanNN τ τ' hτ hτ'
        have h := mul_nonneg (show (0 : ℝ) ≤ 4608 * Cp / vp_c K Cf ^ 2 + 1 by linarith) hm
        nlinarith
      · have hBτ' : D' / 8 < vp_c K Cf * τ'.B / τ'.U := by
          by_contra h2
          exact hA ⟨not_lt.1 hBτ, not_lt.1 h2⟩
        have hswap := caseB τ' τ hτ' hτ hBτ' G₂ G₁ hG₂ hG₁
        have hset : {ζ : Phase | τ.Hit₂ φ t₀ K D' τ' (G₁ ζ) (G₂ ζ)} =
            {ζ : Phase | τ'.Hit₂ φ t₀ K D' τ (G₂ ζ) (G₁ ζ)} := by
          ext ζ; exact gh_hit2_swap φ t₀ K D' τ τ' (G₁ ζ) (G₂ ζ)
        rw [hset]
        refine hswap.trans (ENNReal.ofReal_le_ofReal ?_)
        rw [gh_mean2_comm D' τ' τ]
        have hm := hmeanNN τ τ' hτ hτ'
        have h := mul_nonneg (show (0 : ℝ) ≤ 4608 * Cp / vp_c K Cf ^ 2 + 1 by linarith) hm
        nlinarith
  · exact ⟨1, one_pos, 0, fun f hf => absurd ⟨hf.pad_pos, hf.C_pos⟩ hgood⟩

end ChaosF.Proofs

end
