module

public import ChaosF.Section3.Proofs.RegBootStep
public import ChaosF.Section3.Proofs.RegOccupation2
public import ChaosF.Section3.Proofs.RegBasicRef
public import ChaosF.Section3.RegularDefs

/-! # Part F, Section 3: the bootstrap on the whole block (FILE 7, prefix `rb_`, items 4 and 5)

`rb_all`: the bootstrap hypothesis `rb_Hyp` holds up to the final time `D.tf`.  The set of good times is closed,
contains `0`, and is a right-neighbourhood of each of its points before `D.tf`, by `rb_step` (the constant `5/2` < `3`)
and the continuity of the defect `rb_G`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ} {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}

/-- The defect of the bootstrap hypothesis for the label `j` at the time `u`: nonpositive when the hypothesis holds. -/
noncomputable def rb_G (D : Block N) (H : Entries N) (j : Fin N) (u : ℝ) : ℝ :=
  ‖(D.γ u j).2 - (D.bar u j).2‖ - 3 * (D.δ₀ j + H.Amax D u j)

lemma rb_G_cont (D : Block N) (hD : D.Physical T pad f) (hpad : D.tf < pad) (H : Entries N)
    (hH : H.IsHistory D) (hN : 2 ≤ N) (j : Fin N) : ContinuousOn (rb_G D H j) (Icc 0 D.tf) := by
  unfold rb_G
  have hv : ContinuousOn (fun u => (D.γ u j).2 - (D.bar u j).2) (Icc 0 D.tf) :=
    (phys_vel D hD j).sub (continuous_snd.comp_continuousOn (bar_contOn D hD hpad j))
  exact hv.norm.sub (continuousOn_const.mul (continuousOn_const.add (rh_Amax_contOn D hD hN H hH j)))

lemma rb_delta_pos (D : Block N) (hN : 2 ≤ N) (j : Fin N) : 0 < D.δ₀ j :=
  lt_of_lt_of_le (rs_sc_pos _ N (by omega)) (rbs_delta_ge D (by omega) j)

/-- At time `0` the bootstrap defect is nonpositive: the reference path starts at the actual one. -/
lemma rb_zero (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (hpad : D.tf < pad) (H : Entries N)
    (hH : H.IsHistory D) (j : Fin N) : rb_G D H j 0 ≤ 0 := by
  unfold rb_G
  rw [rg_bar_zero D hD hpad j, sub_self, norm_zero]
  have hA := rh_Amax_nonneg D hD H hH (le_refl (0 : ℝ)) j
  linarith [rb_delta_pos D hN j]

/-- The set of good times is closed in `[0, D.tf]`. -/
lemma rb_closed (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (hpad : D.tf < pad) (H : Entries N)
    (hH : H.IsHistory D) : IsClosed ({t | rb_Hyp D H t} ∩ Icc 0 D.tf) := by
  apply isClosed_of_closure_subset
  intro x hx
  have hxI : x ∈ Icc 0 D.tf := closure_minimal inter_subset_right isClosed_Icc hx
  refine ⟨?_, hxI⟩
  show rb_Hyp D H x
  -- before `x`, the hypothesis holds (approximate `x` from the right by good times)
  have hkey : ∀ u, 0 ≤ u → u < x → ∀ j, u ≤ H.entry D j → D.kind j ≠ Cls.secondary → rb_G D H j u ≤ 0 := by
    intro u hu0 hux j huj hnon
    obtain ⟨v, hvo, hvS⟩ := mem_closure_iff.1 hx (Ioi u) isOpen_Ioi (Set.mem_Ioi.2 hux)
    have hvR : rb_Hyp D H v := hvS.1
    have hv := hvR u ⟨hu0, (Set.mem_Ioi.1 hvo).le⟩ j huj hnon
    unfold rb_G
    linarith
  -- at `x` itself: a limit from the left, or the initial time
  have hx_small : ∀ j, x ≤ H.entry D j → D.kind j ≠ Cls.secondary → rb_G D H j x ≤ 0 := by
    intro j hxj hnon
    rcases eq_or_lt_of_le hxI.1 with h0 | hpos
    · rw [← h0]
      exact rb_zero D hD hN hpad H hH j
    · have hcl : IsClosed (Icc 0 D.tf ∩ rb_G D H j ⁻¹' Iic 0) :=
        rh_closed_sub (rb_G_cont D hD hpad H hH hN j)
      have hsub : Ico 0 x ⊆ Icc 0 D.tf ∩ rb_G D H j ⁻¹' Iic 0 := by
        intro w hw
        refine ⟨⟨hw.1, hw.2.le.trans hxI.2⟩, ?_⟩
        exact hkey w hw.1 hw.2 j (hw.2.le.trans hxj) hnon
      exact (rh_limit hcl hpos hsub).2
  intro u hu j hje hnon
  rcases eq_or_lt_of_le hu.2 with h | h
  · subst h
    have := hx_small j hje hnon
    unfold rb_G at this
    linarith
  · have := hkey u hu.1 h j hje hnon
    unfold rb_G at this
    linarith

/-- Continuation of the bootstrap: if at each good time `x` the velocity defect of a nonsecondary label with
`x ≤ entry` is at most `5/2 (δ₀ + 𝒜)`, then the hypothesis holds up to `D.tf`. -/
lemma rb_continue (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (hpad : D.tf < pad) (H : Entries N)
    (hH : H.IsHistory D)
    (hstep : ∀ x, x ∈ Icc 0 D.tf → rb_Hyp D H x → ∀ j, D.kind j ≠ Cls.secondary → x ≤ H.entry D j →
      ‖(D.γ x j).2 - (D.bar x j).2‖ ≤ 5 / 2 * (D.δ₀ j + H.Amax D x j)) :
    rb_Hyp D H D.tf := by
  have hzero : rb_Hyp D H 0 := by
    intro u hu j hje hnon
    have hu0 : u = 0 := le_antisymm hu.2 hu.1
    subst hu0
    have := rb_zero D hD hN hpad H hH j
    unfold rb_G at this
    linarith
  have hgt : ∀ x ∈ {t | rb_Hyp D H t} ∩ Ico 0 D.tf, {t | rb_Hyp D H t} ∈ 𝓝[>] x := by
    rintro x ⟨hxS, hx0, hxtf⟩
    have hxS' : rb_Hyp D H x := hxS
    have hxI : x ∈ Icc 0 D.tf := ⟨hx0, hxtf.le⟩
    have hQ : ∀ j, ∀ᶠ y in 𝓝[>] x, ∀ u ∈ Icc x y, u ≤ H.entry D j →
        D.kind j ≠ Cls.secondary → rb_G D H j u ≤ 0 := by
      intro j
      by_cases hxj : x ≤ H.entry D j
      · by_cases hnon : D.kind j ≠ Cls.secondary
        · have h5 := hstep x hxI hxS' j hnon hxj
          have hA := rh_Amax_nonneg D hD H hH hx0 j
          have hpos := rb_delta_pos D hN j
          have hGx : rb_G D H j x < 0 := by
            unfold rb_G
            linarith
          have hc : Tendsto (rb_G D H j) (𝓝[Icc 0 D.tf] x) (𝓝 (rb_G D H j x)) :=
            rb_G_cont D hD hpad H hH hN j x ⟨hx0, hxtf.le⟩
          have hev : ∀ᶠ u in 𝓝[Icc 0 D.tf] x, rb_G D H j u < 0 :=
            hc.eventually (Iio_mem_nhds hGx)
          rw [eventually_nhdsWithin_iff] at hev
          obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
          have hm : 0 < min ε (D.tf - x) := lt_min hε (sub_pos.2 hxtf)
          have hyl : ∀ᶠ y in 𝓝[>] x, y < x + min ε (D.tf - x) :=
            nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
          filter_upwards [hyl, self_mem_nhdsWithin] with y hy _
          intro u hu _ _
          have hdist : dist u x < ε := by
            rw [Real.dist_eq, abs_of_nonneg (by linarith [hu.1])]
            linarith [min_le_left ε (D.tf - x), hu.2]
          have hmem : u ∈ Icc 0 D.tf :=
            ⟨by linarith [hu.1], by linarith [min_le_right ε (D.tf - x), hu.2]⟩
          exact (hball hdist hmem).le
        · exact Eventually.of_forall fun _ _ _ _ hns => absurd hns hnon
      · exact Eventually.of_forall fun _ u hu hue _ =>
          absurd hue (not_le.2 (lt_of_lt_of_le (not_le.1 hxj) hu.1))
    filter_upwards [Filter.eventually_all.2 hQ] with y hy
    show rb_Hyp D H y
    intro u hu j hje hnon
    rcases le_or_gt u x with hux | hux
    · exact hxS' u ⟨hu.1, hux⟩ j hje hnon
    · have := hy j u ⟨hux.le, hu.2⟩ hje hnon
      unfold rb_G at this
      linarith
  exact (IsClosed.Icc_subset_of_forall_mem_nhdsWithin (rb_closed D hD hN hpad H hH) hzero hgt)
    ⟨hD.range.1, le_rfl⟩

/-- **Item 4 (`rb_all`)**: the bootstrap hypothesis holds on the whole block, for `N` large, uniformly in the datum. -/
theorem rb_all (T pad Cf cf : ℝ) : ∃ K : ℝ, 0 < K ∧ ∀ m₀ m₁ : ℕ, ∀ CR : ℝ, 0 < CR → ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f → ∀ N : ℕ, N₀ ≤ N → ∀ D : Block N, D.Physical T pad f →
      D.tf < pad → D.m₀ = m₀ → RefTests D.φ D.t₀ D.β D.k (D.γ 0) m₀ K CR D.O →
      D.ForceTests f (CR * logScale N ^ m₁) CR → ∀ H : Entries N, H.IsHistory D → rb_Hyp D H D.tf := by
  obtain ⟨K, hK, hS⟩ := rb_step T pad Cf cf
  refine ⟨K, hK, fun m₀ m₁ CR hCR => ?_⟩
  obtain ⟨c, _, N₀, hS'⟩ := hS m₀ m₁ CR hCR
  refine ⟨max N₀ 2, fun f hC N hN D hD hpad hm hR hF H hH => ?_⟩
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  refine rb_continue D hD hN2 hpad H hH (fun x hx hxR j hnon hxj => ?_)
  exact (hS' f hC N hN0 D hD hpad hm hR hF H hH x hxR hx.2 j hnon x ⟨hx.1, le_rfl⟩ hxj).2

/-! ## Reference tests at a smaller constant, and monotone constants -/

lemma rb_tube_mono {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N) (J : Finset (Fin N))
    (I : Set ℝ) {w₁ w₂ U : ℝ} (hw : w₁ ≤ w₂) (z : Phase) :
    (tubeCount φ t₀ Z J I w₁ U z).card ≤ (tubeCount φ t₀ Z J I w₂ U z).card := by
  apply Finset.card_le_card
  intro j hj
  unfold tubeCount at hj ⊢
  rw [Finset.mem_filter] at hj ⊢
  obtain ⟨hJ, u, hu, h1, h2⟩ := hj
  exact ⟨hJ, u, hu, h1.trans hw, h2⟩

/-- The reference tests at a constant `K₂` give them at every smaller constant `K₁` (the only use of `K` is a width). -/
lemma rb_ref_mono {N : ℕ} {φ : ℝ → ℝ → Phase → Phase} {t₀ β k : ℝ} {Z : Config N} {m₀ : ℕ} {K₁ K₂ CR : ℝ}
    {O : Finset (Fin N)} (hK : K₁ ≤ K₂) (h : RefTests φ t₀ β k Z m₀ K₂ CR O) :
    RefTests φ t₀ β k Z m₀ K₁ CR O := by
  refine { h with tracks_add := ?_ }
  intro e he l U hU1 hU2 u₁ hu₁ u₂ hu₂ hu z hz
  have hM : 0 ≤ max (sc (eB lStar) N) (sc eb N / U) :=
    le_max_of_le_left (by unfold sc; positivity)
  have hw : K₁ * max (sc (eB lStar) N) (sc eb N / U) ≤ K₂ * max (sc (eB lStar) N) (sc eb N / U) :=
    mul_le_mul_of_nonneg_right hK hM
  exact (Nat.cast_le.2 (rb_tube_mono φ t₀ Z _ _ hw z)).trans
    (h.tracks_add e he l hU1 hU2 u₁ hu₁ u₂ hu₂ hu z hz)

/-- Monotonicity of a product `Cx * L * a * b` in the constant, for nonnegative factors. -/
lemma rb_cross_mono {X Cx C L a b : ℝ} (hCC : Cx ≤ C) (hL : 0 ≤ L) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : X ≤ Cx * L * a * b) : X ≤ C * L * a * b :=
  h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC hL) ha) hb)

/-! ## The six clauses of `RegularBounds` with common constants `C`, `c` (exponent `4` of `logScale`) -/

/-- The clauses `velocity`, `position`, `velocity'`, `shift`, `occupation`, `cross` of `RegularBounds`. -/
def rb_six (D : Block N) (H : Entries N) (f : ℝ → Phase → ℝ) (C c : ℝ) : Prop :=
  (∀ u ∈ Icc 0 D.tf, ∀ j, u ≤ H.entry D j → ‖(D.γ u j).2 - (D.bar u j).2‖ ≤ S3.guard N (D.kind j)) ∧
  (∀ u ∈ Icc 0 D.tf, ∀ j, u ≤ H.entry D j → ‖(D.γ u j).1 - (D.bar u j).1‖ ≤ 2 * sc eH N * S3.guard N (D.kind j)) ∧
  (∀ u ∈ Icc 0 D.tf, ∀ j, u ≤ H.entry D j → D.kind j ≠ Cls.secondary →
    ‖(D.γ u j).2 - (D.bar u j).2‖ ≤ H.A D u j + H.Cimp D u j + sc (-c) N * (D.δ₀ j + H.Amax D u j) ∧
    ‖(D.γ u j).2 - (D.bar u j).2‖ ≤ 5 / 2 * (D.δ₀ j + H.Amax D u j)) ∧
  (∀ u ∈ Icc 0 D.tf, ∀ j, u ≤ H.entry D j → D.kind j ≠ Cls.secondary →
    ‖(D.γ u j).1 - (D.bar u j).1‖ ≤ 5 * sc eH N * (D.δ₀ j + H.Amax D u j)) ∧
  (∀ u ∈ Icc 0 D.tf, ∀ x : Pos, ∑ j ∈ Finset.univ.filter (fun j => j ∉ H.cur D u),
    ((1 + ‖x - (D.γ u j).1‖ / D.ε) ^ 3)⁻¹ ≤ C * logScale N ^ 4) ∧
  (∀ i, ∀ t₁ ∈ Icc 0 D.tf, ∀ t₂ ∈ Icc t₁ D.tf, t₂ ≤ H.entry D i →
    H.crossI D t₁ t₂ i ≤ C * logScale N ^ 4 * (charge N / D.ε) *
        (1 / sc (if D.kind i = Cls.primary then eU else eUm) N + (t₂ - t₁) / H.hi D t₂ i) ∧
      H.crossJ D f t₁ t₂ i ≤ C * logScale N ^ 4 * (charge N / D.ε) * (1 + (t₂ - t₁) / H.hi D t₂ i))

/-- A position difference is bounded by the time times a bound on the velocity difference on `[0,u]`. -/
lemma rb_pos_bound (D : Block N) (hD : D.Physical T pad f) (hpad : D.tf < pad) {u : ℝ} (hu : u ∈ Icc 0 D.tf)
    {j : Fin N} {B : ℝ} (hB : ∀ x ∈ Icc 0 u, ‖(D.γ x j).2 - (D.bar x j).2‖ ≤ B) :
    ‖(D.γ u j).1 - (D.bar u j).1‖ ≤ u * B := by
  have hder : ∀ x ∈ Icc 0 u, HasDerivWithinAt (fun y => (D.γ y j).1 - (D.bar y j).1)
      ((D.γ x j).2 - (D.bar x j).2) (Icc 0 u) x := by
    intro x hx
    have hxT : x ∈ Icc 0 D.tf := ⟨hx.1, hx.2.trans hu.2⟩
    have hA := (hD.system.position j (Finset.mem_univ _) x hxT).mono (Icc_subset_Icc_right hu.2)
    have hBd := (rg_bar_hasDeriv D hD hpad j hxT).hasDerivWithinAt (s := Icc 0 u)
    exact hA.sub hBd
  have h0 : (0 : ℝ) ∈ Icc 0 u := ⟨le_rfl, hu.1⟩
  have hu' : u ∈ Icc 0 u := ⟨hu.1, le_rfl⟩
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hB (convex_Icc 0 u) h0 hu'
  rw [rg_bar_zero D hD hpad j, sub_self, sub_zero, sub_zero, Real.norm_of_nonneg hu.1] at key
  rw [mul_comm]
  exact key

/-- **The shift clause**: from the velocity bound `5/2 (δ₀ + 𝒜)` before the entry, the position defect is `≤ 5 H (δ₀ + 𝒜)`. -/
lemma rb_shift (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (hpad : D.tf < pad) (H : Entries N)
    (hH : H.IsHistory D) {u : ℝ} (hu : u ∈ Icc 0 D.tf) {j : Fin N} (hj : u ≤ H.entry D j)
    (hvel : ∀ x ∈ Icc 0 D.tf, x ≤ H.entry D j → ‖(D.γ x j).2 - (D.bar x j).2‖ ≤ 5 / 2 * (D.δ₀ j + H.Amax D x j)) :
    ‖(D.γ u j).1 - (D.bar u j).1‖ ≤ 5 * sc eH N * (D.δ₀ j + H.Amax D u j) := by
  have hX : 0 ≤ D.δ₀ j + H.Amax D u j :=
    add_nonneg (rb_delta_pos D hN j).le (rh_Amax_nonneg D hD H hH hu.1 j)
  have hB0 : 0 ≤ 5 / 2 * (D.δ₀ j + H.Amax D u j) := mul_nonneg (by norm_num) hX
  have hB : ∀ x ∈ Icc 0 u, ‖(D.γ x j).2 - (D.bar x j).2‖ ≤ 5 / 2 * (D.δ₀ j + H.Amax D u j) := by
    intro x hx
    have hmono := rh_Amax_mono D hD hN H hH hx.1 hx.2 hu.2 j
    exact (hvel x ⟨hx.1, hx.2.trans hu.2⟩ (hx.2.trans hj)).trans
      (mul_le_mul_of_nonneg_left (by linarith) (by norm_num))
  have hpos := rb_pos_bound D hD hpad hu hB
  have hup : u ≤ 2 * sc eH N := hu.2.trans hD.range.2
  calc ‖(D.γ u j).1 - (D.bar u j).1‖ ≤ u * (5 / 2 * (D.δ₀ j + H.Amax D u j)) := hpos
    _ ≤ (2 * sc eH N) * (5 / 2 * (D.δ₀ j + H.Amax D u j)) := mul_le_mul_of_nonneg_right hup hB0
    _ = 5 * sc eH N * (D.δ₀ j + H.Amax D u j) := by ring

/-- **Item 5 (`rb_clauses`)**: the six clauses of `RegularBounds`, with one `K`, and constants `C`, `c` depending on `m₀`, `m₁`, `CR`. -/
theorem rb_clauses (T pad Cf cf : ℝ) : ∃ K : ℝ, 0 < K ∧ ∀ m₀ m₁ : ℕ, ∀ CR : ℝ, 0 < CR → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f → ∀ N : ℕ, N₀ ≤ N → ∀ D : Block N, D.Physical T pad f →
      D.tf < pad → D.m₀ = m₀ → RefTests D.φ D.t₀ D.β D.k (D.γ 0) m₀ K CR D.O →
      D.ForceTests f (CR * logScale N ^ m₁) CR → ∀ H : Entries N, H.IsHistory D → rb_six D H f C c := by
  obtain ⟨K1, hK1, hA⟩ := rb_all T pad Cf cf
  obtain ⟨K2, hK2, hS⟩ := rb_step T pad Cf cf
  obtain ⟨K3, hK3, hX⟩ := rx_cross_all T pad Cf cf
  obtain ⟨N₄, hN₄⟩ := ro_large_eventually
  have h1 : K1 ≤ max (max K1 K2) K3 := le_trans (le_max_left K1 K2) (le_max_left _ K3)
  have h2 : K2 ≤ max (max K1 K2) K3 := le_trans (le_max_right K1 K2) (le_max_left _ K3)
  have h3 : K3 ≤ max (max K1 K2) K3 := le_max_right _ K3
  refine ⟨max (max K1 K2) K3, lt_of_lt_of_le hK1 h1, fun m₀ m₁ CR hCR => ?_⟩
  obtain ⟨N₁, hA'⟩ := hA m₀ m₁ CR hCR
  obtain ⟨c, hc, N₂, hS'⟩ := hS m₀ m₁ CR hCR
  obtain ⟨Cx, hCx, N₃, hX'⟩ := hX m₀ CR hCR
  refine ⟨max Cx (48000 * CR + 2), c, lt_of_lt_of_le hCx (le_max_left _ _), hc,
    max (max N₁ N₂) (max N₃ (max N₄ 2)), fun f hC N hN D hD hpad hm hR hF H hH => ?_⟩
  have hN1 : N₁ ≤ N := by omega
  have hN2' : N₂ ≤ N := by omega
  have hN3 : N₃ ≤ N := by omega
  have hN4 : N₄ ≤ N := by omega
  have hD2 : 2 ≤ N := by omega
  have hN1' : 1 ≤ N := by omega
  have hL4 : 0 ≤ logScale N ^ 4 := pow_nonneg (rw_logScale_nonneg hN1') 4
  have hR1 := rb_ref_mono h1 hR
  have hR2 := rb_ref_mono h2 hR
  have hR3 := rb_ref_mono h3 hR
  have hAll : rb_Hyp D H D.tf := hA' f hC N hN1 D hD hpad hm hR1 hF H hH
  have hRm : RefTests D.φ D.t₀ D.β D.k (D.γ 0) D.m₀ (max (max K1 K2) K3) CR D.O := by
    rw [hm]; exact hR
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rg_velocity_clause D H hH hD hpad
  · exact rg_position_clause D H hH hD hpad
  · intro u hu j hj hnon
    exact hS' f hC N hN2' D hD hpad hm hR2 hF H hH D.tf hAll le_rfl j hnon u hu hj
  · intro u hu j hj hnon
    exact rb_shift D hD hD2 hpad H hH hu hj (fun x hx hxj =>
      (hS' f hC N hN2' D hD hpad hm hR2 hF H hH D.tf hAll le_rfl j hnon x hx hxj).2)
  · intro u hu x
    have hocc := ro_occupation D hD hpad hRm H hH (hN₄ N hN4) u hu x
    exact hocc.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hL4)
  · intro i t₁ ht₁ t₂ ht₂ hte
    have hb : rb_Hyp D H t₂ := rb_Hyp_mono hAll ht₂.2
    obtain ⟨b1, b2⟩ := hX' f hC N hN3 D hD hpad hm hR3 H hH i t₁ t₂ ht₁ ht₂ hte hb
    have ha : 0 ≤ charge N / D.ε := div_nonneg (rg_charge_nonneg N) (block_eps_pos D hD2).le
    have hd : 0 ≤ t₂ - t₁ := sub_nonneg.2 ht₂.1
    have hhi : 0 ≤ (t₂ - t₁) / H.hi D t₂ i := div_nonneg hd (rw_hi_pos D H hN1' t₂ i).le
    have hb1 : 0 ≤ 1 / sc (if D.kind i = Cls.primary then eU else eUm) N + (t₂ - t₁) / H.hi D t₂ i :=
      add_nonneg (one_div_pos.2 (rs_sc_pos _ N hN1')).le hhi
    have hb2 : 0 ≤ 1 + (t₂ - t₁) / H.hi D t₂ i := add_nonneg zero_le_one hhi
    exact ⟨rb_cross_mono (le_max_left _ _) hL4 ha hb1 b1, rb_cross_mono (le_max_left _ _) hL4 ha hb2 b2⟩

end ChaosF.Proofs
