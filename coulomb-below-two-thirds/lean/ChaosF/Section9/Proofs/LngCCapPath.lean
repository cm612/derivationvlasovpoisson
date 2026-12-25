module

public import ChaosF.Section3.Proofs.CpCapB1
public import ChaosF.Section9.Proofs.LngBMotion

/-! # Clamped source paths on a long block -/

@[expose] public section

namespace ChaosF.Proofs
open S3 (Block)
open Set Filter Topology

variable {N : ℕ}

private theorem lngC_cap_bar_pos {T pad : ℝ} {f : ℝ → Phase → ℝ}
    (D : Block N) (hD : S9.Physical D T pad f) (hpad : D.tf < pad) (j : Fin N)
    {x : ℝ} (hx : x ∈ Icc 0 D.tf) :
    HasDerivAt (fun u => (D.bar u j).1) (D.bar x j).2 x :=
  (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt x (lngB_bar_deriv D hD hpad j hx)

private theorem lngC_cap_bar_vel {T pad : ℝ} {f : ℝ → Phase → ℝ}
    (D : Block N) (hD : S9.Physical D T pad f) (hpad : D.tf < pad) (j : Fin N)
    {x : ℝ} (hx : x ∈ Icc 0 D.tf) :
    HasDerivAt (fun u => (D.bar u j).2) (E f (D.t₀ + x) (D.bar x j).1) x :=
  (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt x (lngB_bar_deriv D hD hpad j hx)

private lemma lngC_cap_mx_deriv {T pad : ℝ} {f : ℝ → Phase → ℝ} (D : Block N) (hD : S9.Physical D T pad f)
    (hpad : D.tf < pad) (s : ℝ) (j : Fin N) :
    (∀ u ∈ Ioo 0 D.tf, u < s → HasDerivAt (mx_X D s j) (D.γ u j).2 u) ∧
    (∀ u ∈ Ioo 0 D.tf, s < u → HasDerivAt (mx_X D s j) (D.bar u j).2 u) := by
  constructor
  · intro u hu hus
    have hpos : HasDerivAt (fun v => (D.γ v j).1) (D.γ u j).2 u :=
      (hD.system.position j (Finset.mem_univ _) u (Ioo_subset_Icc_self hu)).hasDerivAt
        (Icc_mem_nhds hu.1 hu.2)
    have hev : mx_X D s j =ᶠ[𝓝 u] (fun v => (D.γ v j).1) := by
      filter_upwards [Iio_mem_nhds hus] with v hv
      exact mx_X_before D s j (le_of_lt hv)
    exact hpos.congr_of_eventuallyEq hev
  · intro u hu hsu
    have hb := lngC_cap_bar_pos D hD hpad j (Ioo_subset_Icc_self hu)
    have hd : HasDerivAt (fun v => (D.bar v j).1 + ((D.γ s j).1 - (D.bar s j).1))
        (D.bar u j).2 u := hb.add_const _
    have hev : mx_X D s j =ᶠ[𝓝 u]
        (fun v => (D.bar v j).1 + ((D.γ s j).1 - (D.bar s j).1)) := by
      filter_upwards [Ioi_mem_nhds hsu] with v hv
      simp only [mx_X, min_eq_right (le_of_lt hv)]
    exact hd.congr_of_eventuallyEq hev

/-- On each interval `[a,b]` not containing the stop in its interior, the continued path is `C¹`
with a derivative which is continuous on `[a,b]`. -/
private lemma lngC_cap_mx_c1 {T pad : ℝ} {f : ℝ → Phase → ℝ} (D : Block N) (hD : S9.Physical D T pad f)
    (hpad : D.tf < pad) (s : ℝ) (j : Fin N) {a b : ℝ} (ha : 0 ≤ a) (_hab : a < b) (hb : b ≤ D.tf)
    (hs : s ∉ Ioo a b) :
    ∃ X' : ℝ → Pos, ContinuousOn X' (Icc a b) ∧
      ∀ u ∈ Icc a b, HasDerivWithinAt (mx_X D s j) (X' u) (Icc a b) u := by
  have hsub : Icc a b ⊆ Icc 0 D.tf := Icc_subset_Icc ha hb
  by_cases hsb : s < b
  · have hsa : s ≤ a := by
      by_contra h
      exact hs ⟨lt_of_not_ge h, hsb⟩
    refine ⟨fun u => (D.bar u j).2, ?_, ?_⟩
    · intro u hu
      exact ((lngC_cap_bar_vel D hD hpad j (hsub hu)).continuousAt).continuousWithinAt
    · intro u hu
      have hd : HasDerivWithinAt (fun v => (D.bar v j).1 + ((D.γ s j).1 - (D.bar s j).1))
          (D.bar u j).2 (Icc a b) u :=
        ((lngC_cap_bar_pos D hD hpad j (hsub hu)).hasDerivWithinAt).add_const _
      refine hd.congr (fun v hv => ?_) ?_
      · simp only [mx_X, min_eq_right (hsa.trans hv.1)]
      · simp only [mx_X, min_eq_right (hsa.trans hu.1)]
  · have hbs : b ≤ s := le_of_not_gt hsb
    refine ⟨fun u => (D.γ u j).2, ?_, ?_⟩
    · intro u hu
      have hv := hD.system.velocity j (Finset.mem_univ _) u (hsub hu)
      exact hv.continuousWithinAt.mono (hsub.trans (Icc_subset_Icc le_rfl le_rfl))
    · intro u hu
      have hd : HasDerivWithinAt (fun v => (D.γ v j).1) (D.γ u j).2 (Icc a b) u :=
        (hD.system.position j (Finset.mem_univ _) u (hsub hu)).mono hsub
      refine hd.congr (fun v hv => ?_) ?_
      · exact mx_X_before D s j (hv.2.trans hbs)
      · exact mx_X_before D s j (hu.2.trans hbs)

lemma lngC_cap_mx_contOn {T pad : ℝ} {f : ℝ → Phase → ℝ} (D : Block N) (hD : S9.Physical D T pad f)
    (hpad : D.tf < pad) (s : ℝ) (j : Fin N) (hs : s ∈ Icc 0 D.tf) :
    ContinuousOn (mx_X D s j) (Icc 0 D.tf) := by
  have hb : ContinuousOn (fun u => (D.bar u j).1) (Icc 0 D.tf) := fun u hu =>
    (lngC_cap_bar_pos D hD hpad j hu).continuousAt.continuousWithinAt
  have hg : ContinuousOn (fun u => (D.γ u j).1) (Icc 0 D.tf) := fun u hu =>
    (hD.system.position j (Finset.mem_univ _) u hu).continuousWithinAt
  have hm : ContinuousOn (fun u => min u s) (Icc 0 D.tf) :=
    (continuous_id.min continuous_const).continuousOn
  have hmaps : MapsTo (fun u => min u s) (Icc 0 D.tf) (Icc 0 D.tf) := fun u hu =>
    ⟨le_min hu.1 hs.1, (min_le_right _ _).trans hs.2⟩
  have hgm := hg.comp hm hmaps
  have hbm := hb.comp hm hmaps
  unfold mx_X
  exact hb.add (hgm.sub hbm)

lemma lngC_cap_Xf_cont {T pad : ℝ} {f : ℝ → Phase → ℝ} (D : Block N) (hD : S9.Physical D T pad f)
    (hpad : D.tf < pad) {t s : ℝ} (ht : t ≤ D.tf) (ht0 : 0 ≤ t) (hs : s ∈ Icc 0 t) (j : Fin N) :
    Continuous (cp_cap_Xf D t s j) := by
  have hs' : s ∈ Icc 0 D.tf := ⟨hs.1, hs.2.trans ht⟩
  exact (lngC_cap_mx_contOn D hD hpad s j hs').comp_continuous
    (continuous_const.max (continuous_id.min continuous_const))
    (fun u => cp_cap_clamp_mem ht0 ht)

lemma lngC_cap_Xf_hasDeriv {T pad : ℝ} {f : ℝ → Phase → ℝ} (D : Block N) (hD : S9.Physical D T pad f)
    (hpad : D.tf < pad) {t s : ℝ} (ht : t ≤ D.tf) {u : ℝ} (hu : u ∈ Ioo 0 t) (j : Fin N)
    (hus : u ≠ s) :
    HasDerivAt (cp_cap_Xf D t s j) (if u < s then (D.γ u j).2 else (D.bar u j).2) u := by
  have hev : cp_cap_Xf D t s j =ᶠ[𝓝 u] mx_X D s j := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
    unfold cp_cap_Xf
    rw [cp_cap_clamp_id (Ioo_subset_Icc_self hv)]
  have hut : u ∈ Ioo 0 D.tf := ⟨hu.1, hu.2.trans_le ht⟩
  rcases lt_or_gt_of_ne hus with h | h
  · rw [if_pos h]
    exact ((lngC_cap_mx_deriv D hD hpad s j).1 u hut h).congr_of_eventuallyEq hev
  · rw [if_neg (not_lt.2 h.le)]
    exact ((lngC_cap_mx_deriv D hD hpad s j).2 u hut h).congr_of_eventuallyEq hev

lemma lngC_cap_Xf_contDiff {T pad : ℝ} {f : ℝ → Phase → ℝ} (D : Block N) (hD : S9.Physical D T pad f)
    (hpad : D.tf < pad) {t s : ℝ} (ht : t ≤ D.tf) (ht0 : 0 ≤ t) (j : Fin N)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ t) (hsab : s ∉ Ioo a b) :
    ContDiffOn ℝ 1 (cp_cap_Xf D t s j) (Icc a b) := by
  obtain ⟨X', hX'c, hX'd⟩ := lngC_cap_mx_c1 D hD hpad s j ha hab (hb.trans ht) hsab
  have h1 : ContDiffOn ℝ 1 (mx_X D s j) (Icc a b) :=
    cp_cap_contDiffOn_of_deriv hab (fun u hu => hX'd u hu) hX'c
  refine h1.congr (fun u hu => ?_)
  unfold cp_cap_Xf
  rw [cp_cap_clamp_id ⟨ha.trans hu.1, hu.2.trans hb⟩]

lemma lngC_cap_Vf_cont {T pad : ℝ} {f : ℝ → Phase → ℝ} (D : Block N) (hD : S9.Physical D T pad f)
    (hpad : D.tf < pad) {t : ℝ} (ht : t ≤ D.tf) (ht0 : 0 ≤ t) (j : Fin N) :
    Continuous (cp_cap_Vf D t j) := by
  have hb : ContinuousOn (fun u => (D.bar u j).2) (Icc 0 D.tf) := fun u hu =>
    (lngC_cap_bar_vel D hD hpad j hu).continuousAt.continuousWithinAt
  exact hb.comp_continuous (continuous_const.max (continuous_id.min continuous_const))
    (fun u => cp_cap_clamp_mem ht0 ht)

lemma lngC_cap_Vf_hasDeriv {T pad : ℝ} {f : ℝ → Phase → ℝ} (D : Block N) (hD : S9.Physical D T pad f)
    (hpad : D.tf < pad) {t : ℝ} (ht : t ≤ D.tf) {u : ℝ} (hu : u ∈ Ioo 0 t) (j : Fin N) :
    HasDerivAt (cp_cap_Vf D t j) (E f (D.t₀ + u) (D.bar u j).1) u := by
  have hev : cp_cap_Vf D t j =ᶠ[𝓝 u] (fun v => (D.bar v j).2) := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
    unfold cp_cap_Vf
    rw [cp_cap_clamp_id (Ioo_subset_Icc_self hv)]
  exact (lngC_cap_bar_vel D hD hpad j ⟨hu.1.le, hu.2.le.trans ht⟩).congr_of_eventuallyEq hev

lemma lngC_cap_Vf_contDiff {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    (D : Block N) (hD : S9.Physical D T pad f) (hpad : D.tf < pad) {t : ℝ} (ht : t ≤ D.tf)
    (j : Fin N) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ t) :
    ContDiffOn ℝ 1 (cp_cap_Vf D t j) (Icc a b) := by
  have hbar : ContinuousOn (fun x => (D.bar x j).1) (Icc 0 D.tf) := fun x hx =>
    (lngC_cap_bar_pos D hD hpad j hx).continuousAt.continuousWithinAt
  have hE := cp_cap_E_path hf hD.range.1 hpad hD.start hbar
  have h1 : ContDiffOn ℝ 1 (fun u => (D.bar u j).2) (Icc a b) :=
    cp_cap_contDiffOn_of_deriv hab (fun u hu => (lngC_cap_bar_vel D hD hpad j
      ⟨ha.trans hu.1, hu.2.trans (hb.trans ht)⟩).hasDerivWithinAt)
      (hE.mono (Icc_subset_Icc ha (hb.trans ht)))
  refine h1.congr (fun u hu => ?_)
  unfold cp_cap_Vf
  rw [cp_cap_clamp_id ⟨ha.trans hu.1, hu.2.trans hb⟩]
/-- The reference velocity is `C`-Lipschitz on `[0,t]` when the field is bounded by `C` there. -/
lemma lngC_cap_Vf_lip {T pad : ℝ} {f : ℝ → Phase → ℝ} (D : Block N) (hD : S9.Physical D T pad f)
    (hpad : D.tf < pad) {t : ℝ} (ht : t ≤ D.tf) (j : Fin N) {C : ℝ}
    (hC : ∀ x ∈ Icc 0 t, ‖E f (D.t₀ + x) (D.bar x j).1‖ ≤ C) {u v : ℝ} (hu : u ∈ Icc 0 t)
    (hv : v ∈ Icc 0 t) : ‖cp_cap_Vf D t j v - cp_cap_Vf D t j u‖ ≤ C * ‖v - u‖ := by
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x => (D.bar x j).2) (f' := fun x => E f (D.t₀ + x) (D.bar x j).1) (s := Icc 0 t)
    (fun x hx => (lngC_cap_bar_vel D hD hpad j ⟨hx.1, hx.2.trans ht⟩).hasDerivWithinAt) hC
    (convex_Icc 0 t) hu hv
  have e1 : cp_cap_Vf D t j v = (D.bar v j).2 := by
    unfold cp_cap_Vf; rw [cp_cap_clamp_id hv]
  have e2 : cp_cap_Vf D t j u = (D.bar u j).2 := by
    unfold cp_cap_Vf; rw [cp_cap_clamp_id hu]
  rw [e1, e2]
  exact key

end ChaosF.Proofs
