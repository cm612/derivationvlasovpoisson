module

public import ChaosF.Section3.HistoryDefs
public import ChaosF.Section3.RegularDefs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add

/-! # Part F, Section 3: the continued source path (FILE MxPath, prefix `mx_`)

`mx_X D s j u` is the reference position `X̄_j(u)` up to the stop `s`, continued after `s` with the
velocity of the reference: it equals the physical position before `s`, and it is `C¹` on each
interval not containing `s`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- The continued source path `X_j(u) = X̄_j(u) + (X_j(min u s) - X̄_j(min u s))`. -/
noncomputable def mx_X (D : Block N) (s : ℝ) (j : Fin N) (u : ℝ) : Pos :=
  (D.bar u j).1 + ((D.γ (min u s) j).1 - (D.bar (min u s) j).1)

lemma mx_X_before (D : Block N) (s : ℝ) (j : Fin N) {u : ℝ} (hu : u ≤ s) :
    mx_X D s j u = (D.γ u j).1 := by
  simp only [mx_X, min_eq_left hu]
  abel

lemma mx_X_dev (D : Block N) (s : ℝ) (j : Fin N) (u : ℝ) :
    ‖mx_X D s j u - (D.bar u j).1‖ = ‖(D.γ (min u s) j).1 - (D.bar (min u s) j).1‖ := by
  simp [mx_X]

/-- The reference position is `C¹` with derivative the reference velocity. -/
lemma mx_bar_hasDeriv {T pad : ℝ} {f : ℝ → Phase → ℝ} (D : Block N) (hD : D.Physical T pad f)
    (hpad : D.tf < pad) (j : Fin N) {x : ℝ} (hx : x ∈ Icc 0 D.tf) :
    HasDerivAt (fun u => (D.bar u j).1) (D.bar x j).2 x := by
  have hp : 0 < pad := lt_of_le_of_lt hD.range.1 hpad
  have hm0 : D.t₀ ∈ paddedWindow T pad :=
    ⟨by linarith [hD.start.1], by linarith [hD.start.2]⟩
  have hmx : D.t₀ + x ∈ paddedWindow T pad :=
    ⟨by linarith [hD.start.1, hx.1], by linarith [hD.start.2, hx.2]⟩
  have h1 := hD.flow.deriv D.t₀ hm0 (D.t₀ + x) hmx (D.γ 0 j)
  have h2 : HasDerivAt (fun u : ℝ => D.t₀ + u) 1 x := by
    simpa using (hasDerivAt_id x).const_add D.t₀
  have h3 := h1.scomp x h2
  have h4 := (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt x h3
  simpa [Function.comp_def, Block.bar, ref] using h4

/-- The reference velocity is `C¹` with derivative the reference acceleration. -/
lemma mx_bar_snd_hasDeriv {T pad : ℝ} {f : ℝ → Phase → ℝ} (D : Block N) (hD : D.Physical T pad f)
    (hpad : D.tf < pad) (j : Fin N) {x : ℝ} (hx : x ∈ Icc 0 D.tf) :
    HasDerivAt (fun u => (D.bar u j).2) (E f (D.t₀ + x) (D.bar x j).1) x := by
  have hp : 0 < pad := lt_of_le_of_lt hD.range.1 hpad
  have hm0 : D.t₀ ∈ paddedWindow T pad :=
    ⟨by linarith [hD.start.1], by linarith [hD.start.2]⟩
  have hmx : D.t₀ + x ∈ paddedWindow T pad :=
    ⟨by linarith [hD.start.1, hx.1], by linarith [hD.start.2, hx.2]⟩
  have h1 := hD.flow.deriv D.t₀ hm0 (D.t₀ + x) hmx (D.γ 0 j)
  have h2 : HasDerivAt (fun u : ℝ => D.t₀ + u) 1 x := by
    simpa using (hasDerivAt_id x).const_add D.t₀
  have h3 := h1.scomp x h2
  have h4 := (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt x h3
  simpa [Function.comp_def, Block.bar, ref] using h4

lemma mx_X_deriv {T pad : ℝ} {f : ℝ → Phase → ℝ} (D : Block N) (hD : D.Physical T pad f)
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
    have hb := mx_bar_hasDeriv D hD hpad j (Ioo_subset_Icc_self hu)
    have hd : HasDerivAt (fun v => (D.bar v j).1 + ((D.γ s j).1 - (D.bar s j).1))
        (D.bar u j).2 u := hb.add_const _
    have hev : mx_X D s j =ᶠ[𝓝 u]
        (fun v => (D.bar v j).1 + ((D.γ s j).1 - (D.bar s j).1)) := by
      filter_upwards [Ioi_mem_nhds hsu] with v hv
      simp only [mx_X, min_eq_right (le_of_lt hv)]
    exact hd.congr_of_eventuallyEq hev

/-- On each interval `[a,b]` not containing the stop in its interior, the continued path is `C¹`
with a derivative which is continuous on `[a,b]`. -/
lemma mx_X_c1 {T pad : ℝ} {f : ℝ → Phase → ℝ} (D : Block N) (hD : D.Physical T pad f)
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
      exact ((mx_bar_snd_hasDeriv D hD hpad j (hsub hu)).continuousAt).continuousWithinAt
    · intro u hu
      have hd : HasDerivWithinAt (fun v => (D.bar v j).1 + ((D.γ s j).1 - (D.bar s j).1))
          (D.bar u j).2 (Icc a b) u :=
        ((mx_bar_hasDeriv D hD hpad j (hsub hu)).hasDerivWithinAt).add_const _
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

end ChaosF.Proofs
