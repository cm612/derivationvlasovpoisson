module

public import RieszChaos.ProofsB.VarConc.VarConcB

/-! # Helpers E: averaging of a mesh sum over translations (TeX 2240-2250) -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal

namespace RieszChaos.ProofsB

/-- The integrand `s ↦ g s` cut at `t`. -/
noncomputable def concCut (g : ℝ → ℝ≥0∞) (t : ℝ) (s : ℝ) : ℝ≥0∞ :=
  if s < t then g s else 0

lemma concCut_measurable {g : ℝ → ℝ≥0∞} (hg : Measurable g) (t : ℝ) :
    Measurable (concCut g t) := by
  unfold concCut
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) hg measurable_const

/-- Translation of a restricted integral: `∫_{[0,H)} F(θ + c) dθ = ∫_{[c, c+H)} F`. -/
lemma conc_piece (F : ℝ → ℝ≥0∞) (c H : ℝ) :
    ∫⁻ θ in Ico 0 H, F (θ + c) = ∫⁻ s in Ico c (c + H), F s := by
  rw [← lintegral_indicator measurableSet_Ico, ← lintegral_indicator measurableSet_Ico]
  have hpt : ∀ θ : ℝ, (Ico 0 H).indicator (fun θ => F (θ + c)) θ =
      (Ico c (c + H)).indicator F (θ + c) := by
    intro θ
    by_cases h : θ ∈ Ico 0 H
    · have h' : θ + c ∈ Ico c (c + H) := ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [indicator_of_mem h, indicator_of_mem h']
    · have h' : θ + c ∉ Ico c (c + H) := by
        intro hh
        exact h ⟨by linarith [hh.1], by linarith [hh.2]⟩
      rw [indicator_of_notMem h, indicator_of_notMem h']
  simp_rw [hpt]
  exact lintegral_add_right_eq_self (fun s => (Ico c (c + H)).indicator F s) c

/-- Tiling: the translates `Ico (jH) ((j+1)H)` for `j < n` cover `Ico 0 (nH)`. -/
lemma conc_tile {F : ℝ → ℝ≥0∞} {H : ℝ} (hH : 0 < H) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∫⁻ θ in Ico 0 H, F (θ + j * H)
      = ∫⁻ s in Ico 0 (n * H), F s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hpiece : ∫⁻ θ in Ico 0 H, F (θ + (n : ℝ) * H)
        = ∫⁻ s in Ico ((n : ℝ) * H) (((n + 1 : ℕ) : ℝ) * H), F s := by
      rw [conc_piece F ((n : ℝ) * H) H]
      congr 2
      push_cast
      ring
    rw [hpiece, ← lintegral_union measurableSet_Ico Set.Ico_disjoint_Ico_same]
    congr 1
    rw [Set.Ico_union_Ico_eq_Ico]
    · exact mul_nonneg (Nat.cast_nonneg n) hH.le
    · apply mul_le_mul_of_nonneg_right _ hH.le
      push_cast
      linarith

/-- The cut integrand integrated over `[0, MH)` is the integral over `[0, t)`. -/
lemma conc_cut_window {g : ℝ → ℝ≥0∞} {t H : ℝ} (hH : 0 < H) (ht : 0 ≤ t) (M : ℕ)
    (htM : t ≤ M * H) :
    ∫⁻ s in Ico 0 (M * H), concCut g t s = ∫⁻ s in Ico 0 t, g s := by
  have hsub : Ico 0 t ⊆ Ico 0 (M * H) := fun s hs => ⟨hs.1, lt_of_lt_of_le hs.2 htM⟩
  rw [← lintegral_indicator measurableSet_Ico, ← lintegral_indicator measurableSet_Ico]
  apply lintegral_congr
  intro s
  by_cases hI : s ∈ Ico 0 t
  · rw [indicator_of_mem (hsub hI), indicator_of_mem hI, concCut, if_pos hI.2]
  · rw [indicator_of_notMem hI]
    by_cases hM : s ∈ Ico 0 (M * H)
    · rw [indicator_of_mem hM, concCut]
      split_ifs with hst
      · exact absurd ⟨hM.1, hst⟩ hI
      · rfl
    · rw [indicator_of_notMem hM]

/-- The mesh sum over `j < M` of the cut integrand, translated by `j H`, integrates over
`[0, H)` to the integral over `[0, t)`. -/
lemma conc_avg_identity {g : ℝ → ℝ≥0∞} (hg : Measurable g) {H t : ℝ} (hH : 0 < H)
    (ht : 0 ≤ t) (M : ℕ) (htM : t ≤ M * H) :
    ∫⁻ θ in Ico 0 H, ∑ j ∈ Finset.range M, concCut g t (θ + j * H)
      = ∫⁻ s in Ico 0 t, g s := by
  have hm : ∀ j : ℕ, Measurable (fun θ : ℝ => concCut g t (θ + j * H)) := fun j =>
    (concCut_measurable hg t).comp (measurable_id.add_const _)
  rw [lintegral_finsetSum _ (fun j _ => hm j),
    conc_tile (F := concCut g t) hH M, conc_cut_window hH ht M htM]

/-- A good translate: some `θ ∈ [0, H)` has mesh sum at most the average plus `δ`. -/
lemma conc_exists_small {g : ℝ → ℝ≥0∞} (hg : Measurable g) {H t : ℝ} (hH : 0 < H)
    (ht : 0 ≤ t) (M : ℕ) (htM : t ≤ M * H) (hfin : ∫⁻ s in Ico 0 t, g s ≠ ∞)
    {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ θ ∈ Ico 0 H, ∑ j ∈ Finset.range M, concCut g t (θ + j * H)
      ≤ (∫⁻ s in Ico 0 t, g s) * (ENNReal.ofReal H)⁻¹ + δ := by
  by_contra hcon
  push_neg at hcon
  have hlow : ∫⁻ θ in Ico 0 H, ((∫⁻ s in Ico 0 t, g s) * (ENNReal.ofReal H)⁻¹ + δ)
      ≤ ∫⁻ θ in Ico 0 H, ∑ j ∈ Finset.range M, concCut g t (θ + j * H) := by
    apply setLIntegral_mono' measurableSet_Ico
    intro θ hθ
    exact (hcon θ hθ).le
  rw [conc_avg_identity hg hH ht M htM, setLIntegral_const, Real.volume_Ico, sub_zero] at hlow
  have hHpos : ENNReal.ofReal H ≠ 0 := (ENNReal.ofReal_pos.2 hH).ne'
  have hHtop : ENNReal.ofReal H ≠ ∞ := ENNReal.ofReal_ne_top
  have hAH : (∫⁻ s in Ico 0 t, g s) * (ENNReal.ofReal H)⁻¹ * ENNReal.ofReal H
      = ∫⁻ s in Ico 0 t, g s := by
    rw [mul_assoc, ENNReal.inv_mul_cancel hHpos hHtop, mul_one]
  rw [add_mul, hAH] at hlow
  have hc : δ * ENNReal.ofReal H ≠ 0 := mul_ne_zero hδ hHpos
  have h2 : δ * ENNReal.ofReal H ≤ 0 :=
    ENNReal.le_of_add_le_add_left hfin (by simpa using hlow)
  exact hc (nonpos_iff_eq_zero.1 h2)

end RieszChaos.ProofsB
