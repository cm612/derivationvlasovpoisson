module

public import ChaosF.Final.Proofs.ThpLoc8
public import CoulombCutoff.Infra.VP.Continuation
public import CoulombCutoff.Infra.VP.NonVacuity

/-! # Job T2, part 3: continuation, forward and two-sided global existence for tail data

Mirrors of Part A `Continuation.lean` (`IsGoodForward`, `vp_extend_forward`), `GlobalExistence.lean`
(`vp_global_existence_forward`) and `NonVacuity.lean` (`exists_vpSolution_of_isShortDatum`), with
`IsShortDatum` ↦ `TheTail`, `IsLocalDatum` ↦ `IsLocalDatum'`, and `∇ log f_t` ↦ `Df_t` with the tail
bound. `exists_limit_of_extend` (generic) is imported from Part A. -/

@[expose] public section

namespace CoulombCutoff.Thp

open MeasureTheory Set Filter

/-- A forward solution on `(-δ₀, S)` with datum `f_in` at `0`, and tail-bounded gradient
`‖Df_t‖ ≤ B₁ e^{-c|v|}` for each `t ∈ [0, S)` (the restart property). -/
def IsGoodForwardT (ω δ₀ c : ℝ) (fin : Phase → ℝ) (S : ℝ) (f : ℝ → Phase → ℝ) : Prop :=
  IsClassicalVPSolutionOn ω (Ioo (-δ₀) S) f ∧ f 0 = fin ∧
    ∀ t ∈ Ico 0 S, ∃ B₁ : ℝ, ∀ z, ‖fderiv ℝ (f t) z‖ ≤ B₁ * Real.exp (-(c * ‖z.2‖))

/-- One continuation step (mirror of Part A `vp_extend_forward`). -/
theorem thp_extend_forward {ω : ℝ} (hω : ω = 1 ∨ ω = -1) (c M B δ₀ : ℝ) (hδ₀ : 0 < δ₀)
    (T : ℝ) :
    ∃ h : ℝ, 0 < h ∧ ∀ (fin : Phase → ℝ) (S : ℝ) (f : ℝ → Phase → ℝ), TheTail c M B fin →
      0 < S → S ≤ T → IsGoodForwardT ω δ₀ c fin S f →
      ∃ g, IsGoodForwardT ω δ₀ c fin (S + h) g ∧ ∀ t ≤ S - 1, g t = f t := by
  obtain ⟨A, hA⟩ := thp_isLocalDatum_of_solutionOn hω T c M B
  obtain ⟨δ, hδ, hloc⟩ := thp_local_existence_uniform hω A c
  have hh0 : 0 < min 1 (δ / 2) := lt_min one_pos (half_pos hδ)
  refine ⟨min 1 (δ / 2), hh0, fun fin S f hfin hS hST hf => ?_⟩
  have hh1 : min 1 (δ / 2) ≤ 1 := min_le_left _ _
  have hh2 : min 1 (δ / 2) ≤ δ / 2 := min_le_right _ _
  obtain ⟨hfs, hf0, hfB⟩ := hf
  -- restart time `t₁ = max 0 (S - h) ∈ [0, S)`
  set t₁ := max 0 (S - min 1 (δ / 2)) with ht₁
  have ht₁0 : 0 ≤ t₁ := le_max_left _ _
  have ht₁S : t₁ < S := max_lt hS (by linarith)
  have ht₁h : S - min 1 (δ / 2) ≤ t₁ := le_max_right _ _
  have ht₁J : t₁ ∈ Ioo (-δ₀) S := ⟨by linarith, ht₁S⟩
  have hdat : IsLocalDatum' A c (f t₁) :=
    hA (Ioo (-δ₀) S) fin f t₁ hfin hfs ⟨by linarith, hS⟩ ht₁J ht₁0 (ht₁S.le.trans hST) hf0
      (hfB t₁ ⟨ht₁0, ht₁S⟩)
  -- local solution from `f t₁`, shifted to start at `t₁`
  obtain ⟨u, hu, hu0, huB⟩ := hloc (f t₁) hdat
  have hus := hu.timeShift t₁
  have h0 : f t₁ = (fun t => u (t - t₁)) t₁ := by
    show f t₁ = u (t₁ - t₁)
    rw [sub_self, hu0]
  have ht₁J₂ : t₁ ∈ (fun t : ℝ => t - t₁) ⁻¹' Ioo (-δ) δ := by
    show t₁ - t₁ ∈ Ioo (-δ) δ
    rw [sub_self]; exact ⟨by linarith, hδ⟩
  have hg := hfs.glue hus ht₁J ht₁J₂ h0
  have hsub : Ioo (-δ₀) (S + min 1 (δ / 2)) ⊆
      (Ioo (-δ₀) S ∩ Iic t₁) ∪ ((fun t : ℝ => t - t₁) ⁻¹' Ioo (-δ) δ ∩ Ici t₁) := by
    intro t ht
    rcases le_or_gt t t₁ with hle | hlt
    · exact Or.inl ⟨⟨ht.1, hle.trans_lt ht₁S⟩, hle⟩
    · refine Or.inr ⟨?_, hlt.le⟩
      show t - t₁ ∈ Ioo (-δ) δ
      exact ⟨by linarith, by linarith [ht.2]⟩
  refine ⟨glueAt t₁ f (fun t => u (t - t₁)),
    ⟨hg.mono isOpen_Ioo ordConnected_Ioo hsub, ?_, ?_⟩, ?_⟩
  · rw [glueAt_of_le ht₁0, hf0]
  · intro t ht
    rcases le_or_gt t t₁ with hle | hlt
    · rw [glueAt_of_le hle]; exact hfB t ⟨ht.1, hle.trans_lt ht₁S⟩
    · rw [glueAt_of_ge h0 hlt.le]
      exact huB (t - t₁) ⟨by linarith, by linarith [ht.2]⟩
  · intro t ht
    rw [glueAt_of_le (by linarith)]

/-- Forward global existence for a tail datum (mirror of Part A `vp_global_existence_forward`). -/
theorem thp_global_forward {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {c M B : ℝ} {fin : Phase → ℝ}
    (hfin : TheTail c M B fin) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ f : ℝ → Phase → ℝ,
      IsClassicalVPSolutionOn ω (Set.Ioi (-δ)) f ∧ f 0 = fin := by
  obtain ⟨δ₀, hδ₀, hloc⟩ := thp_local_existence_uniform hω M c
  obtain ⟨f₀, hf₀, hf₀0, hf₀reg⟩ := hloc fin hfin.isLocalDatum'
  have h₀ : IsGoodForwardT ω δ₀ c fin δ₀ f₀ :=
    ⟨hf₀, hf₀0, fun t ht => hf₀reg t ⟨by linarith [ht.1], ht.2⟩⟩
  obtain ⟨S, F, f, hSm, hS, hP, hfF⟩ := exists_limit_of_extend (IsGoodForwardT ω δ₀ c fin) hδ₀ h₀
    (fun T => by
      obtain ⟨h, hh, hext⟩ := thp_extend_forward hω c M B δ₀ hδ₀ T
      exact ⟨h, hh, fun S f hS hST hPf => hext fin S f hfin hS hST hPf⟩)
  have hJ : Monotone (fun n => Set.Ioo (-δ₀) (S n - 1)) := fun n m hnm =>
    Set.Ioo_subset_Ioo_right (by linarith [hSm hnm])
  have hsol := IsClassicalVPSolutionOn.of_iUnion hJ (F := F)
    (fun n => (hP n).2.1.mono isOpen_Ioo Set.ordConnected_Ioo
      (Set.Ioo_subset_Ioo_right (by linarith)))
    (fun n t ht => hfF n t ht.2.le)
  have hU : (⋃ n, Set.Ioo (-δ₀) (S n - 1)) = Set.Ioi (-δ₀) := by
    ext t
    simp only [Set.mem_iUnion, Set.mem_Ioo, Set.mem_Ioi]
    constructor
    · rintro ⟨n, h, -⟩; exact h
    · intro h
      obtain ⟨n, hn⟩ := (hS.eventually_gt_atTop (t + 1)).exists
      exact ⟨n, h, by linarith⟩
  rw [hU] at hsol
  refine ⟨δ₀, hδ₀, f, hsol, ?_⟩
  obtain ⟨n, hn⟩ := (hS.eventually_gt_atTop 1).exists
  rw [hfF n 0 (by linarith), (hP n).2.2.1]

/-- Two-sided global existence for a tail datum (mirror of Part A `exists_vpSolution_of_isShortDatum`:
forward solution, time-reversed solution of the reflected datum, glued at `t = 0`). -/
theorem thp_exists_vpSolution {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {c M B : ℝ} {fin : Phase → ℝ}
    (hfin : TheTail c M B fin) :
    ∃ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f ∧ f 0 = fin := by
  obtain ⟨δ₁, hδ₁, f₁, hf₁, hf₁0⟩ := thp_global_forward hω hfin
  obtain ⟨δ₂, hδ₂, g, hg, hg0⟩ := thp_global_forward hω hfin.reflect
  have hr := hg.timeReverse
  have hpre : ((fun t : ℝ => -t) ⁻¹' Set.Ioi (-δ₂)) = Set.Iio δ₂ := by
    ext t; simp
  rw [hpre] at hr
  have h0 : timeReverse g 0 = f₁ 0 := by
    funext z
    simp only [timeReverse, neg_zero, hg0, hf₁0, neg_neg]
  have hf := IsClassicalVPSolutionOn.glue hr hf₁ (t₀ := 0) (show (0 : ℝ) ∈ Set.Iio δ₂ by simp [hδ₂])
    (show (0 : ℝ) ∈ Set.Ioi (-δ₁) by simp [hδ₁]) h0
  have hu : (Set.Iio δ₂ ∩ Set.Iic 0) ∪ (Set.Ioi (-δ₁) ∩ Set.Ici 0) = Set.univ := by
    ext t
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Iio, Set.mem_Iic, Set.mem_Ioi,
      Set.mem_Ici, Set.mem_univ, iff_true]
    rcases le_total t 0 with h | h
    · exact Or.inl ⟨by linarith, h⟩
    · exact Or.inr ⟨by linarith, h⟩
  rw [hu] at hf
  refine ⟨glueAt 0 (timeReverse g) f₁, (isClassicalVPSolution_iff_on_univ ω _).2 hf, ?_⟩
  rw [glueAt_of_le le_rfl, h0, hf₁0]

end CoulombCutoff.Thp
