module

public import ChaosF.Gen.Defs
public import ChaosF.Section3.Proofs.MxPath
public import ChaosF.Section5.Proofs.FieldIntegralJets
public import ChaosF.Section5.Proofs.SpatialDensityJets

/-! # Part F, Section 3: `capacity_of`, the clamped source paths (FILE CpCapB1, prefix `cp_cap_`)

The sources `X e u = mx_X D s j (clamp u)` and `V e u = (D.bar (clamp u) j).2` with the clamp of `u`
to `[0,t]`: continuity, `C¹` on the intervals avoiding the stop, the derivatives, the Lipschitz
bound of the reference velocity and the continuity of the field along the reference path. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- The data restricted to a smaller padded window. -/
lemma cp_cap_chaos_sub {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad C c f)
    {T' pad' : ℝ} (hT' : 0 < T') (hp' : 0 < pad') (hsub : paddedWindow T' pad' ⊆ paddedWindow T pad) :
    BaseData T' pad' C c f where
  T_pos := hT'
  pad_pos := hp'
  C_pos := hf.C_pos
  c_pos := hf.c_pos
  smooth := hf.smooth.mono (prod_mono hsub subset_rfl)
  positive := fun t ht z => hf.positive t (hsub ht) z
  probability := fun t ht => hf.probability t (hsub ht)
  equation := fun t ht z => hf.equation t (hsub ht) z
  density_derivatives := fun t ht z j hj => hf.density_derivatives t (hsub ht) z j hj
  field_derivatives := fun t ht z j hj => hf.field_derivatives t (hsub ht) z j hj
  score_derivatives := fun t ht z j h1 hj => hf.score_derivatives t (hsub ht) z j h1 hj
  smooth4 := hf.smooth4.mono (prod_mono hsub subset_rfl)

/-- The field is continuous along the reference path (through the clamped jets of the field). -/
lemma cp_cap_E_path {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad C c f)
    {tf t₀ : ℝ} (htf : 0 ≤ tf) (hpad : tf < pad) (ht₀ : t₀ ∈ Icc 0 T) {g : ℝ → Pos}
    (hg : ContinuousOn g (Icc 0 tf)) :
    ContinuousOn (fun x => E f (t₀ + x) (g x)) (Icc 0 tf) := by
  have hsub : paddedWindow (T + tf) (pad - tf) ⊆ paddedWindow T pad := by
    unfold paddedWindow
    apply Ioo_subset_Ioo <;> linarith
  have hf' := cp_cap_chaos_sub hf (T' := T + tf) (pad' := pad - tf)
    (by linarith [ht₀.1, hf.T_pos]) (by linarith) hsub
  have hjoint : Continuous (Function.uncurry (clampedField (T + tf) (pad - tf) f)) :=
    (clampedField_jets hf').1.first.joint
  have hmap : ContinuousOn (fun x => (t₀ + x, g x)) (Icc 0 tf) :=
    (continuous_const.add continuous_id).continuousOn.prodMk hg
  have hcomp := hjoint.comp_continuousOn hmap
  refine hcomp.congr (fun x hx => ?_)
  have hc : fieldClamp (T + tf) (pad - tf) (t₀ + x) = t₀ + x := by
    unfold fieldClamp
    rw [min_eq_right (by linarith [ht₀.2, hx.2]), max_eq_right (by linarith [ht₀.1, hx.1])]
  show E f (t₀ + x) (g x) = clampedField (T + tf) (pad - tf) f (t₀ + x) (g x)
  simp only [clampedField, hc]

/-- A function with derivative within the interval and a continuous derivative is `C¹` there. -/
lemma cp_cap_contDiffOn_of_deriv {g g' : ℝ → Pos} {a b : ℝ} (hab : a < b)
    (hd : ∀ u ∈ Icc a b, HasDerivWithinAt g (g' u) (Icc a b) u) (hc : ContinuousOn g' (Icc a b)) :
    ContDiffOn ℝ 1 g (Icc a b) := by
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hab)]
  refine ⟨fun u hu => (hd u hu).differentiableWithinAt, ?_⟩
  exact hc.congr (fun u hu => (hd u hu).derivWithin (uniqueDiffOn_Icc hab u hu))

lemma cp_cap_clamp_id {u t : ℝ} (hu : u ∈ Icc 0 t) : max 0 (min u t) = u := by
  rw [min_eq_left hu.2, max_eq_right hu.1]

lemma cp_cap_clamp_mem {u t tf : ℝ} (ht0 : 0 ≤ t) (htf : t ≤ tf) : max 0 (min u t) ∈ Icc 0 tf :=
  ⟨le_max_left _ _, max_le (ht0.trans htf) ((min_le_right _ _).trans htf)⟩

/-- The clamped source path with stop `s`. -/
noncomputable def cp_cap_Xf (D : Block N) (t s : ℝ) (j : Fin N) (u : ℝ) : Pos :=
  mx_X D s j (max 0 (min u t))

/-- The clamped reference velocity. -/
noncomputable def cp_cap_Vf (D : Block N) (t : ℝ) (j : Fin N) (u : ℝ) : Pos :=
  (D.bar (max 0 (min u t)) j).2

lemma cp_cap_mx_contOn {T pad : ℝ} {f : ℝ → Phase → ℝ} (D : Block N) (hD : D.Physical T pad f)
    (hpad : D.tf < pad) (s : ℝ) (j : Fin N) (hs : s ∈ Icc 0 D.tf) :
    ContinuousOn (mx_X D s j) (Icc 0 D.tf) := by
  have hb : ContinuousOn (fun u => (D.bar u j).1) (Icc 0 D.tf) := fun u hu =>
    (mx_bar_hasDeriv D hD hpad j hu).continuousAt.continuousWithinAt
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

lemma cp_cap_Xf_cont {T pad : ℝ} {f : ℝ → Phase → ℝ} (D : Block N) (hD : D.Physical T pad f)
    (hpad : D.tf < pad) {t s : ℝ} (ht : t ≤ D.tf) (ht0 : 0 ≤ t) (hs : s ∈ Icc 0 t) (j : Fin N) :
    Continuous (cp_cap_Xf D t s j) := by
  have hs' : s ∈ Icc 0 D.tf := ⟨hs.1, hs.2.trans ht⟩
  exact (cp_cap_mx_contOn D hD hpad s j hs').comp_continuous
    (continuous_const.max (continuous_id.min continuous_const))
    (fun u => cp_cap_clamp_mem ht0 ht)

lemma cp_cap_Xf_hasDeriv {T pad : ℝ} {f : ℝ → Phase → ℝ} (D : Block N) (hD : D.Physical T pad f)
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
    exact ((mx_X_deriv D hD hpad s j).1 u hut h).congr_of_eventuallyEq hev
  · rw [if_neg (not_lt.2 h.le)]
    exact ((mx_X_deriv D hD hpad s j).2 u hut h).congr_of_eventuallyEq hev

lemma cp_cap_Xf_contDiff {T pad : ℝ} {f : ℝ → Phase → ℝ} (D : Block N) (hD : D.Physical T pad f)
    (hpad : D.tf < pad) {t s : ℝ} (ht : t ≤ D.tf) (ht0 : 0 ≤ t) (j : Fin N)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ t) (hsab : s ∉ Ioo a b) :
    ContDiffOn ℝ 1 (cp_cap_Xf D t s j) (Icc a b) := by
  obtain ⟨X', hX'c, hX'd⟩ := mx_X_c1 D hD hpad s j ha hab (hb.trans ht) hsab
  have h1 : ContDiffOn ℝ 1 (mx_X D s j) (Icc a b) :=
    cp_cap_contDiffOn_of_deriv hab (fun u hu => hX'd u hu) hX'c
  refine h1.congr (fun u hu => ?_)
  unfold cp_cap_Xf
  rw [cp_cap_clamp_id ⟨ha.trans hu.1, hu.2.trans hb⟩]

lemma cp_cap_Vf_cont {T pad : ℝ} {f : ℝ → Phase → ℝ} (D : Block N) (hD : D.Physical T pad f)
    (hpad : D.tf < pad) {t : ℝ} (ht : t ≤ D.tf) (ht0 : 0 ≤ t) (j : Fin N) :
    Continuous (cp_cap_Vf D t j) := by
  have hb : ContinuousOn (fun u => (D.bar u j).2) (Icc 0 D.tf) := fun u hu =>
    (mx_bar_snd_hasDeriv D hD hpad j hu).continuousAt.continuousWithinAt
  exact hb.comp_continuous (continuous_const.max (continuous_id.min continuous_const))
    (fun u => cp_cap_clamp_mem ht0 ht)

lemma cp_cap_Vf_hasDeriv {T pad : ℝ} {f : ℝ → Phase → ℝ} (D : Block N) (hD : D.Physical T pad f)
    (hpad : D.tf < pad) {t : ℝ} (ht : t ≤ D.tf) {u : ℝ} (hu : u ∈ Ioo 0 t) (j : Fin N) :
    HasDerivAt (cp_cap_Vf D t j) (E f (D.t₀ + u) (D.bar u j).1) u := by
  have hev : cp_cap_Vf D t j =ᶠ[𝓝 u] (fun v => (D.bar v j).2) := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
    unfold cp_cap_Vf
    rw [cp_cap_clamp_id (Ioo_subset_Icc_self hv)]
  exact (mx_bar_snd_hasDeriv D hD hpad j ⟨hu.1.le, hu.2.le.trans ht⟩).congr_of_eventuallyEq hev

lemma cp_cap_Vf_contDiff {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad Cf cf f)
    (D : Block N) (hD : D.Physical T pad f) (hpad : D.tf < pad) {t : ℝ} (ht : t ≤ D.tf)
    (j : Fin N) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ t) :
    ContDiffOn ℝ 1 (cp_cap_Vf D t j) (Icc a b) := by
  have hbar : ContinuousOn (fun x => (D.bar x j).1) (Icc 0 D.tf) := fun x hx =>
    (mx_bar_hasDeriv D hD hpad j hx).continuousAt.continuousWithinAt
  have hE := cp_cap_E_path hf hD.range.1 hpad hD.start hbar
  have h1 : ContDiffOn ℝ 1 (fun u => (D.bar u j).2) (Icc a b) :=
    cp_cap_contDiffOn_of_deriv hab (fun u hu => (mx_bar_snd_hasDeriv D hD hpad j
      ⟨ha.trans hu.1, hu.2.trans (hb.trans ht)⟩).hasDerivWithinAt)
      (hE.mono (Icc_subset_Icc ha (hb.trans ht)))
  refine h1.congr (fun u hu => ?_)
  unfold cp_cap_Vf
  rw [cp_cap_clamp_id ⟨ha.trans hu.1, hu.2.trans hb⟩]

/-- The field is bounded by the constant of the data. -/
lemma cp_cap_E_bound {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad C c f) {x : ℝ}
    (hx : x ∈ paddedWindow T pad) (z : Pos) : ‖E f x z‖ ≤ C := by
  have h := hf.field_derivatives x hx (z, 0) 0 (by norm_num)
  simp only [norm_iteratedFDeriv_zero] at h
  linarith [norm_nonneg (score f x (z, 0))]

/-- The reference velocity is `C`-Lipschitz on `[0,t]` when the field is bounded by `C` there. -/
lemma cp_cap_Vf_lip {T pad : ℝ} {f : ℝ → Phase → ℝ} (D : Block N) (hD : D.Physical T pad f)
    (hpad : D.tf < pad) {t : ℝ} (ht : t ≤ D.tf) (j : Fin N) {C : ℝ}
    (hC : ∀ x ∈ Icc 0 t, ‖E f (D.t₀ + x) (D.bar x j).1‖ ≤ C) {u v : ℝ} (hu : u ∈ Icc 0 t)
    (hv : v ∈ Icc 0 t) : ‖cp_cap_Vf D t j v - cp_cap_Vf D t j u‖ ≤ C * ‖v - u‖ := by
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x => (D.bar x j).2) (f' := fun x => E f (D.t₀ + x) (D.bar x j).1) (s := Icc 0 t)
    (fun x hx => (mx_bar_snd_hasDeriv D hD hpad j ⟨hx.1, hx.2.trans ht⟩).hasDerivWithinAt) hC
    (convex_Icc 0 t) hu hv
  have e1 : cp_cap_Vf D t j v = (D.bar v j).2 := by
    unfold cp_cap_Vf; rw [cp_cap_clamp_id hv]
  have e2 : cp_cap_Vf D t j u = (D.bar u j).2 := by
    unfold cp_cap_Vf; rw [cp_cap_clamp_id hu]
  rw [e1, e2]
  exact key

end ChaosF.Proofs
