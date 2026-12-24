module

public import ChaosF.Section3.Proofs.RegHyp2
public import ChaosF.Section3.Proofs.VisitCountsDisc
public import ChaosF.Section3.Proofs.VisitOne
public import ChaosF.Section3.Proofs.MeetProb
public import ChaosF.Section3.Proofs.RegOccupation2
public import ChaosF.Section3.Proofs.RegBasicRef

/-! # Part F, Section 3: restart of a regular particle at a time `s` (FILE 5, prefix `rr_`, part 3)

For a label `i` not yet entered, the reference path of the mark `z` with `ref φ t₀ s z = γ s i` stays close to the reference
path of `γ 0 i` (the bar), and therefore close to the physical path `γ · i` up to the entry time: this is item 2 of the brief. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ} {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}

/-- The sup-norm distance of two phases, bounded componentwise. -/
lemma rr_norm_sub_le {x y : Phase} {δ : ℝ} (h1 : ‖x.1 - y.1‖ ≤ δ) (h2 : ‖x.2 - y.2‖ ≤ δ) : ‖x - y‖ ≤ δ := by
  rw [Prod.norm_def]
  exact max_le (by simpa using h1) (by simpa using h2)

lemma rr_norm_fst_le {x y : Phase} {δ : ℝ} (h : ‖x - y‖ ≤ δ) : ‖x.1 - y.1‖ ≤ δ := by
  have := norm_fst_le (x - y)
  rw [Prod.fst_sub] at this
  linarith

lemma rr_norm_snd_le {x y : Phase} {δ : ℝ} (h : ‖x - y‖ ≤ δ) : ‖x.2 - y.2‖ ≤ δ := by
  have := norm_snd_le (x - y)
  rw [Prod.snd_sub] at this
  linarith

/-- The flow from the base `t₀ + s` back to `t₀` composed with the forward reference path. -/
lemma rr_fwd (φ : ℝ → ℝ → Phase → Phase) (hφ : RepulsiveChaos.ReferenceFlow T pad f φ) {t₀ s u : ℝ}
    (h0 : t₀ ∈ paddedWindow T pad) (hs : t₀ + s ∈ paddedWindow T pad) (hu : t₀ + u ∈ paddedWindow T pad) (p : Phase) :
    ref φ t₀ u (φ t₀ (t₀ + s) p) = ref φ (t₀ + s) (u - s) p := by
  unfold ref
  rw [show t₀ + s + (u - s) = t₀ + u by ring]
  exact hφ.comp (t₀ + u) hu t₀ h0 (t₀ + s) hs p

/-- The reference path of the base `t₀ + s` at time `0`. -/
lemma rr_ref_zero (φ : ℝ → ℝ → Phase → Phase) (hφ : RepulsiveChaos.ReferenceFlow T pad f φ) {b : ℝ}
    (hb : b ∈ paddedWindow T pad) (z : Phase) : ref φ b 0 z = z :=
  vc_ref_zero T pad f φ hφ b hb z

/-- Forward and backward reference paths are inverse: `ref φ t₀ s (φ t₀ (t₀+s) p) = p` for the flow as a whole. -/
lemma rr_ref_inv (φ : ℝ → ℝ → Phase → Phase) (hφ : RepulsiveChaos.ReferenceFlow T pad f φ) {t₀ s : ℝ}
    (h0 : t₀ ∈ paddedWindow T pad) (hs : t₀ + s ∈ paddedWindow T pad) (p : Phase) :
    ref φ t₀ s (φ t₀ (t₀ + s) p) = p := by
  rw [rr_fwd φ hφ h0 hs hs p, sub_self, rr_ref_zero φ hφ hs p]

/-- Derivative of the first component of a Phase-valued path. -/
lemma rr_fst_hasDeriv {g : ℝ → Phase} {g' : Phase} {x : ℝ} (h : HasDerivAt g g' x) :
    HasDerivAt (fun w => (g w).1) g'.1 x :=
  (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt x h

/-- The reflection `(x, v) ↦ (x, -v)`, an isometry, used to run the Gronwall estimate backwards in time. -/
def rr_refl (y : Phase) : Phase := (y.1, -y.2)

lemma rr_refl_sub (y y' : Phase) : ‖rr_refl y - rr_refl y'‖ = ‖y - y'‖ := by
  have hv : ‖-y.2 - -y'.2‖ = ‖y.2 - y'.2‖ := by
    rw [← norm_neg]
    congr 1
    abel
  simp only [rr_refl, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, hv]

lemma rr_snd_hasDeriv {g : ℝ → Phase} {g' : Phase} {x : ℝ} (h : HasDerivAt g g' x) :
    HasDerivAt (fun w => (g w).2) g'.2 x :=
  (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt x h

lemma rr_refl_hasDeriv {g : ℝ → Phase} {g' : Phase} {x : ℝ} (h : HasDerivAt g g' x) :
    HasDerivAt (fun w => rr_refl (g w)) (rr_refl g') x :=
  (rr_fst_hasDeriv h).prodMk (rr_snd_hasDeriv h).neg

/-- Backward Gronwall: two paths which are `δ`-close at time `s` are `(21/20) δ`-close at time `0`. -/
lemma rr_back (φ : ℝ → ℝ → Phase → Phase) (hf : ChaosData T pad Cf cf f)
    (hφ : RepulsiveChaos.ReferenceFlow T pad f φ) {t₀ s : ℝ} (hs : 0 ≤ s)
    (h0 : t₀ ∈ paddedWindow T pad) (hwin : ∀ v ∈ Icc (0 : ℝ) s, t₀ + v ∈ paddedWindow T pad)
    (hK : max 1 Cf * s ≤ 1 / 21) (p q : Phase) {δ : ℝ} (hδ : ‖ref φ t₀ s p - ref φ t₀ s q‖ ≤ δ) :
    ‖p - q‖ ≤ 21 / 20 * δ := by
  have hCf : 0 ≤ Cf := hf.C_pos.le
  have hm1 : (0 : ℝ) ≤ max 1 Cf := le_trans zero_le_one (le_max_left _ _)
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  have hsv : ∀ v ∈ Icc (0 : ℝ) (0 + s), s - v ∈ Icc (0 : ℝ) s := fun v hv => by
    rw [zero_add] at hv
    exact ⟨by linarith [hv.2], by linarith [hv.1]⟩
  -- the reflected path of the mark `w`, parametrised by the backward time `v`
  have hd : ∀ w : Phase, ∀ v ∈ Icc (0 : ℝ) (0 + s), HasDerivAt (fun v => rr_refl (ref φ t₀ (s - v) w))
      ((rr_refl (ref φ t₀ (s - v) w)).2,
        RepulsiveChaos.E f (t₀ + (s - v)) (rr_refl (ref φ t₀ (s - v) w)).1) v := by
    intro w v hv
    have hr : HasDerivAt (fun y => ref φ t₀ y w) ((ref φ t₀ (s - v) w).2,
        RepulsiveChaos.E f (t₀ + (s - v)) (ref φ t₀ (s - v) w).1) (s - v) :=
      sp_ref_deriv T pad f φ hφ t₀ (s - v) h0 (hwin (s - v) (hsv v hv)) w
    have hc := hr.comp_const_sub s v
    convert rr_refl_hasDeriv hc using 1
    simp [rr_refl]
  have hF : ∀ v ∈ Icc (0 : ℝ) (0 + s), ∀ x y : Pos,
      ‖(fun v x => RepulsiveChaos.E f (t₀ + (s - v)) x) v x - (fun v x => RepulsiveChaos.E f (t₀ + (s - v)) x) v y‖
        ≤ Cf * ‖x - y‖ := fun v hv x y => sp_E_lip T pad Cf cf f hf _ (hwin (s - v) (hsv v hv)) x y
  have h0' : ‖(fun v => rr_refl (ref φ t₀ (s - v) p)) 0 - (fun v => rr_refl (ref φ t₀ (s - v) q)) 0‖ ≤ δ := by
    show ‖rr_refl (ref φ t₀ (s - 0) p) - rr_refl (ref φ t₀ (s - 0) q)‖ ≤ δ
    rw [sub_zero, rr_refl_sub]
    exact hδ
  have hg := sp_gron Cf s δ 0 (fun v => rr_refl (ref φ t₀ (s - v) p)) (fun v => rr_refl (ref φ t₀ (s - v) q))
    (fun v x => RepulsiveChaos.E f (t₀ + (s - v)) x) hs (fun v hv => hd p v hv) (fun v hv => hd q v hv) hF h0' s
    ⟨hs, by linarith⟩
  have hend : ∀ w : Phase, rr_refl (ref φ t₀ (s - s) w) = rr_refl w := fun w => by
    rw [sub_self, vc_ref_zero T pad f φ hφ t₀ h0 w]
  have hexp := sp_exp_small (max 1 Cf * s) (mul_nonneg hm1 hs) hK
  rw [hend p, hend q, rr_refl_sub] at hg
  have hfin : δ * Real.exp (max 1 Cf * s) ≤ δ * (21 / 20) := mul_le_mul_of_nonneg_left hexp hδ0
  linarith

lemma rr_eP_nonneg : 0 ≤ eP := by unfold eP eta; norm_num

lemma rr_eD_mono {a b : ℝ} (h : a ≤ b) : eD a ≤ eD b := by
  unfold eD
  nlinarith [rr_eP_nonneg]

lemma rr_bar_shift (φ : ℝ → ℝ → Phase → Phase) (hφ : RepulsiveChaos.ReferenceFlow T pad f φ) {t₀ s u : ℝ}
    (h0 : t₀ ∈ paddedWindow T pad) (hs : t₀ + s ∈ paddedWindow T pad) (hu : t₀ + u ∈ paddedWindow T pad) (y : Phase) :
    ref φ (t₀ + s) (u - s) (ref φ t₀ s y) = ref φ t₀ u y := by
  unfold ref
  rw [show t₀ + s + (u - s) = t₀ + u by ring]
  exact hφ.comp (t₀ + u) hu (t₀ + s) hs t₀ h0 y

/-- Item 1: the value of `ê` before the entry is at most `sc eds N`, for `N` large (uniform in the block). -/
lemma rr_eHat_le :
    ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ∀ n : ℕ, N₀ ≤ n → ∀ (D : Block n) (H : Entries n), D.Physical T pad f →
      D.tf < pad → H.IsHistory D → ∀ {t : ℝ}, t ∈ Icc 0 D.tf → ∀ i : Fin n, t ≤ H.entry D i → H.eHat D t i ≤ sc eds n := by
  have hex := section3_exponents (7 / 10) ⟨by norm_num, by norm_num⟩
  obtain ⟨-, -, hX, -⟩ := hex
  obtain ⟨-, -, -, hl, hE, -, -, -⟩ := hX
  obtain ⟨N₁, hN₁⟩ := rg_pow_small (eD EStar) eds 6 1 hE (by norm_num) (by norm_num)
  refine ⟨max N₁ 2, fun f n hn D H hD hpad hH t ht i hti => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hK := hN₁ n hn1
  have hsc : 0 ≤ sc (eD EStar) n := (rs_sc_pos _ n (by omega)).le
  unfold Entries.eHat
  split_ifs with hk
  · exact le_rfl
  · obtain ⟨hA, -⟩ := rh_cap D hD hn2 H hH ht hti hk
    have hE0 : (0 : ℝ) ≤ EStar := by unfold EStar; norm_num
    have hδ : D.δ₀ i ≤ sc (eD EStar) n := by
      unfold Block.δ₀
      split_ifs with hp
      · have h1 : ed0 ≤ eD EStar := by
          unfold eD
          have := mul_nonneg hE0 rr_eP_nonneg
          linarith
        exact rg_sc_le h1 n (by omega)
      · exact rg_sc_le (le_of_lt hl) n (by omega)
    have hg : sc (eD (D.g₀ i)) n ≤ sc (eD EStar) n := by
      unfold Block.g₀
      split_ifs
      · exact le_rfl
      · exact rg_sc_le (rr_eD_mono (by unfold aStar EStar; norm_num)) n (by omega)
    linarith

/-- Item 2 (restart): the physical path of an unentered label is, from any time `s ≤ t`, within `3 ê` of the reference path
of a mark `z` with `ref φ t₀ s z = γ s i`; the mark has size at most `N^7`. -/
theorem rr_restart (T pad Cf cf : ℝ) :
    ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f → ∀ N : ℕ, N₀ ≤ N → ∀ D : Block N, D.Physical T pad f →
      D.tf < pad → ∀ H : Entries N, H.IsHistory D →
      ∀ t : ℝ, rb_Hyp D H t → t ≤ D.tf → ∀ i : Fin N, i ∉ D.O → ‖D.γ 0 i‖ ≤ N → t ≤ H.entry D i →
      ∀ s ∈ Icc 0 t, ∃ z : Phase, ref D.φ D.t₀ s z = D.γ s i ∧ ‖z.1‖ + ‖z.2‖ ≤ (N : ℝ) ^ 7 ∧
        ∀ u ∈ Icc s t, ‖(D.γ u i).2 - (ref D.φ D.t₀ u z).2‖ ≤ 3 * H.eHat D t i ∧
          ‖(D.γ u i).1 - (ref D.φ D.t₀ u z).1‖ ≤ 3 * H.eHat D t i * (u - s) := by
  have hM : (1 : ℝ) ≤ max 1 Cf := le_max_left _ _
  have hM0 : (0 : ℝ) < max 1 Cf := by linarith
  obtain ⟨N₁, hN₁⟩ := vp_sc_small (1 / (42 * max 1 Cf)) (one_div_pos.mpr (by positivity))
  obtain ⟨N₂, hN₂⟩ := (rr_eHat_le (T := T) (pad := pad))
  refine ⟨max (max N₁ N₂) 2, fun f hf N hN D hD hpad H hH t hyp ht i _hO hγ hti s hs => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN2' : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2'
  have hsc : sc eH N ≤ 1 / (42 * max 1 Cf) := hN₁ N hN1
  have hsc' : sc eH N * (42 * max 1 Cf) ≤ 1 := by
    have h1 : 1 / (42 * max 1 Cf) * (42 * max 1 Cf) = 1 := by field_simp
    have h2 := mul_le_mul_of_nonneg_right hsc (by positivity : (0 : ℝ) ≤ 42 * max 1 Cf)
    linarith
  have hsH : 2 * sc eH N * max 1 Cf ≤ 1 / 21 := by nlinarith
  have hsc2 : 2 * sc eH N ≤ 1 := by nlinarith
  have ht0 : 0 ≤ t := hs.1.trans hs.2
  have hsD : s ∈ Icc 0 D.tf := ⟨hs.1, hs.2.trans ht⟩
  have htD : t ∈ Icc 0 D.tf := ⟨ht0, ht⟩
  have hsT : s ∈ Icc 0 t := hs
  have hspw : D.t₀ + s ∈ paddedWindow T pad := rg_shift_mem D hD hpad hsD
  have h0pw : D.t₀ ∈ paddedWindow T pad := rg_t0_mem D hD hpad
  have hF := hD.flow
  have hê : 0 < H.eHat D t i := rh_eHat_pos D hD H hH (by omega) ht0 i
  have hE := hN₂ f N hN2 D H hD hpad hH htD i hti
  have hsds : sc eds N ≤ 1 := ro_sc_le_one eds (by unfold eds eta; norm_num) N (by omega)
  have hsle : s ≤ 2 * sc eH N := hs.2.trans (ht.trans hD.range.2)
  have hsle' : t - s ≤ 2 * sc eH N := by linarith [hs.1, ht, hD.range.2]
  -- the mark `z` with `ref φ t₀ s z = γ s i`
  obtain ⟨z, hzdef⟩ : ∃ z : Phase, z = D.φ D.t₀ (D.t₀ + s) (D.γ s i) := ⟨_, rfl⟩
  have href : ref D.φ D.t₀ s z = D.γ s i := by
    rw [hzdef]
    exact rr_ref_inv D.φ hF h0pw hspw (D.γ s i)
  -- closeness at the time `s`
  have hclose_s : ‖D.γ s i - D.bar s i‖ ≤ H.eHat D t i := by
    apply rr_norm_sub_le
    · exact (rh_target_pos D hD hpad hN2' H hH hyp ht hsT (hs.2.trans hti)).trans (mul_le_of_le_one_left hê.le hsc2)
    · exact rh_target_vel D hD hpad hN2' H hH hyp ht hsT (hs.2.trans hti)
  -- backward Gronwall: the mark is close to the label `0`
  have hwin : ∀ v ∈ Icc (0 : ℝ) s, D.t₀ + v ∈ paddedWindow T pad := fun v hv =>
    rg_shift_mem D hD hpad ⟨hv.1, hv.2.trans (hs.2.trans ht)⟩
  have hK : max 1 Cf * s ≤ 1 / 21 := by
    calc max 1 Cf * s ≤ max 1 Cf * (2 * sc eH N) := mul_le_mul_of_nonneg_left hsle hM0.le
      _ = 2 * sc eH N * max 1 Cf := by ring
      _ ≤ 1 / 21 := hsH
  have hback : ‖z - D.γ 0 i‖ ≤ 21 / 20 * H.eHat D t i := by
    exact rr_back D.φ hf hF hs.1 h0pw hwin hK z (D.γ 0 i) (δ := H.eHat D t i) (by rw [href]; exact hclose_s)
  have hzN : ‖z‖ ≤ N + 21 / 20 := by
    have := norm_sub_norm_le z (D.γ 0 i)
    have h1 : H.eHat D t i ≤ 1 := hE.trans hsds
    nlinarith
  have hnorm : ‖z.1‖ + ‖z.2‖ ≤ (N : ℝ) ^ 7 := by
    have h1 := norm_fst_le z
    have h2 := norm_snd_le z
    have h6 : (2 : ℝ) ^ 6 ≤ (N : ℝ) ^ 6 := pow_le_pow_left₀ (by norm_num) hNr 6
    have h7 : (N : ℝ) ^ 7 = (N : ℝ) ^ 6 * N := by ring
    nlinarith
  refine ⟨z, href, hnorm, fun u hu => ?_⟩
  have hbar_shift : ∀ u ∈ Icc s t, D.bar u i = ref D.φ (D.t₀ + s) (u - s) (D.bar s i) := fun u hu =>
    (rr_bar_shift D.φ hF h0pw hspw (rg_shift_mem D hD hpad ⟨hs.1.trans hu.1, hu.2.trans ht⟩) (D.γ 0 i)).symm
  have hzU : ∀ u ∈ Icc s t, ref D.φ D.t₀ u z = ref D.φ (D.t₀ + s) (u - s) (D.γ s i) := fun u hu => by
    rw [hzdef]
    exact rr_fwd D.φ hF h0pw hspw (rg_shift_mem D hD hpad ⟨hs.1.trans hu.1, hu.2.trans ht⟩) (D.γ s i)
  -- closeness of the reference paths, from the value `ê` at the time `s`
  have hrefbar : ∀ u ∈ Icc s t, ‖ref D.φ D.t₀ u z - D.bar u i‖ ≤ 2 * H.eHat D t i := by
    intro u hu
    have h3 : 3 * ((t - s) / 3) = t - s := by ring
    have hvc := vc_ref_close T pad Cf cf f hf D.φ hF (D.t₀ + s) ((t - s) / 3) hspw
      (by linarith [hs.2]) (fun v hv => by
        rw [h3] at hv
        have := rg_shift_mem D hD hpad (x := s + v) ⟨by linarith [hv.1, hs.1], by linarith [hv.2, ht]⟩
        rwa [← add_assoc] at this)
      (by
        rw [h3]
        calc max 1 Cf * (t - s) ≤ max 1 Cf * (2 * sc eH N) := mul_le_mul_of_nonneg_left hsle' hM0.le
          _ = 2 * sc eH N * max 1 Cf := by ring
          _ ≤ 1 / 21 := hsH) (D.γ s i) (D.bar s i) (H.eHat D t i) hclose_s (u - s)
      (by rw [h3]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    rw [hzU u hu, hbar_shift u hu]
    exact hvc
  have hvel : ∀ u ∈ Icc s t, ‖(D.γ u i).2 - (ref D.φ D.t₀ u z).2‖ ≤ 3 * H.eHat D t i := by
    intro u hu
    have huT : u ∈ Icc 0 t := ⟨hs.1.trans hu.1, hu.2⟩
    have h1 := rh_target_vel D hD hpad hN2' H hH hyp ht huT (hu.2.trans hti)
    have h2 := rr_norm_snd_le (hrefbar u hu)
    have e : (D.γ u i).2 - (ref D.φ D.t₀ u z).2 =
        ((D.γ u i).2 - (D.bar u i).2) - ((ref D.φ D.t₀ u z).2 - (D.bar u i).2) := by abel
    rw [e]
    have h3 := norm_sub_le ((D.γ u i).2 - (D.bar u i).2) ((ref D.φ D.t₀ u z).2 - (D.bar u i).2)
    linarith
  have hder : ∀ u ∈ Icc s t, HasDerivWithinAt (fun w => (D.γ w i).1 - (ref D.φ D.t₀ w z).1)
      ((D.γ u i).2 - (ref D.φ D.t₀ u z).2) (Icc s t) u := by
    intro u hu
    have huD : u ∈ Icc 0 D.tf := ⟨hs.1.trans hu.1, hu.2.trans ht⟩
    have hsub : Icc s t ⊆ Icc 0 D.tf := fun x hx => ⟨hs.1.trans hx.1, hx.2.trans ht⟩
    have hA := (hD.system.position i (Finset.mem_univ _) u huD).mono hsub
    have hB := rr_fst_hasDeriv (sp_ref_deriv T pad f D.φ hF D.t₀ u h0pw (rg_shift_mem D hD hpad huD) z)
    exact hA.sub hB.hasDerivWithinAt
  have hcon := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hvel (convex_Icc s t)
    (⟨le_rfl, hs.2⟩ : s ∈ Icc s t) hu
  have hgs : (D.γ s i).1 - (ref D.φ D.t₀ s z).1 = 0 := by rw [href, sub_self]
  simp only [hgs, sub_zero] at hcon
  have hn : ‖u - s‖ = u - s := Real.norm_of_nonneg (by linarith [hu.1])
  rw [hn] at hcon
  exact ⟨hvel u hu, hcon⟩

end ChaosF.Proofs
