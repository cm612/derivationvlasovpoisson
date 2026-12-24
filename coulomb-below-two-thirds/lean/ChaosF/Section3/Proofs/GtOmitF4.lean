module

public import ChaosF.Section3.Proofs.GtOmitF3b
public import ChaosF.Section3.Proofs.GtAllField

/-! # The fields of the omitted classes (`GtOmitF4`): inclusions of the moving tests

The fields of `RefTests` are counts over `live O Q`, for a predicate `Q` (for example `cls = κ`).
Here the counts are compared with the filters of `GtOmitF2` (labels outside `O'` with a group of
size at most `m₀`, the class predicate, and the membership in the test set `gS`), for a general `Q`.
We also record the class facts used in `gg_omit`, and the intersection of two good events. -/

@[expose] public section

open MeasureTheory Set Finset Classical
open scoped ENNReal

namespace ChaosF.Proofs

open ChaosF S3 RepulsiveChaos

/-- Membership in `live O Q`. -/
lemma gf_live_mem {N : ℕ} (O : Finset (Fin N)) (Q : Fin N → Prop) (j : Fin N) :
    j ∈ live O Q ↔ j ∉ O ∧ Q j := by
  simp [live]

/-- Tube counts over `live O' Q` lie in the filter of `GtOmitF2`, with the predicate `Q`. -/
lemma gf_tube_sub {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N) (O' : Finset (Fin N))
    (m₀ : ℕ) (hsize : ∀ i, i ∉ O' → (group φ t₀ Z i).card ≤ m₀) (Q : Fin N → Prop)
    (u₁ u₂ w U : ℝ) (z : Phase) :
    tubeCount φ t₀ Z (live O' Q) (Icc u₁ u₂) w U z ⊆
      Finset.univ.filter (fun j => j ∉ O' ∧ (group φ t₀ Z j).card ≤ m₀ ∧ Q j ∧
        Z j ∈ gS φ t₀ ⟨z, u₁, u₂ - u₁, w, U⟩ 16) := by
  intro j hj
  obtain ⟨hjL, u, hu, h1, h2⟩ := Finset.mem_filter.1 hj
  obtain ⟨hjO, hQ⟩ := (gf_live_mem O' Q j).1 hjL
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hjO, hsize j hjO, hQ, ?_⟩
  refine ⟨u, ?_, h1, h2⟩
  rw [add_sub_cancel]
  exact hu

/-- Ball counts over `live O' Q`, with a member `i` as centre: the members hit the test of `Z i`. -/
lemma gf_ball_sub {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N) (O' : Finset (Fin N))
    (m₀ : ℕ) (hsize : ∀ i, i ∉ O' → (group φ t₀ Z i).card ≤ m₀) (Q : Fin N → Prop)
    (hsp : ∀ i ∉ O', ‖(Z i).2‖ ≤ (logScale N) ^ 2 ∧ ‖Z i‖ ≤ N)
    (hN : 1 ≤ N) (u : ℝ) (hu : 0 ≤ u) (hlip : ∀ z z' : Phase, ‖ref φ t₀ u z - ref φ t₀ u z'‖ ≤ 2 * ‖z - z'‖)
    (x : Pos) (r : ℝ) (hr : 0 ≤ r) (i : Fin N) (hi : i ∈ ballCount φ t₀ Z (live O' Q) u r x) :
    ballCount φ t₀ Z (live O' Q) u r x ⊆
      Finset.univ.filter (fun j => j ∉ O' ∧ (group φ t₀ Z j).card ≤ m₀ ∧ Q j ∧
        Z j ∈ gS φ t₀ ⟨Z i, u, 0, 2 * r, (N : ℝ) ^ 2⟩ 16) := by
  have hi' : ‖(ref φ t₀ u (Z i)).1 - x‖ ≤ r := (Finset.mem_filter.1 hi).2
  have hiO : i ∉ O' := ((gf_live_mem O' Q i).1 (Finset.mem_filter.1 hi).1).1
  intro j hj
  obtain ⟨hjL, hjr⟩ := Finset.mem_filter.1 hj
  obtain ⟨hjO, hQj⟩ := (gf_live_mem O' Q j).1 hjL
  have hjx : ‖(ref φ t₀ u (Z j)).1 - x‖ ≤ r := hjr
  have hiN := hsp i hiO
  have hjN := hsp j hjO
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hjO, hsize j hjO, hQj, ?_⟩
  refine ⟨u, ?_, ?_, ?_⟩
  · simp
  · have htri := norm_sub_le_norm_sub_add_norm_sub (ref φ t₀ u (Z i)).1 x (ref φ t₀ u (Z j)).1
    have e : ‖(ref φ t₀ u (Z j)).1 - x‖ = ‖x - (ref φ t₀ u (Z j)).1‖ := norm_sub_rev _ _
    show ‖(ref φ t₀ u (Z i)).1 - (ref φ t₀ u (Z j)).1‖ ≤ 2 * r
    linarith
  · have hL := hlip (Z i) (Z j)
    have hz : ‖Z i - Z j‖ ≤ 2 * (N : ℝ) := by
      have := norm_sub_le (Z i) (Z j)
      linarith [hiN.2, hjN.2]
    have h1 : ‖(ref φ t₀ u (Z i)).2 - (ref φ t₀ u (Z j)).2‖ ≤ 2 * ‖Z i - Z j‖ := gg_snd_close hL
    have hN0 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    show ‖(ref φ t₀ u (Z i)).2 - (ref φ t₀ u (Z j)).2‖ ≤ 16 * (N : ℝ) ^ 2
    have h2 : ‖(ref φ t₀ u (Z i)).2 - (ref φ t₀ u (Z j)).2‖ ≤ 4 * (N : ℝ) := by linarith
    have h3 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
      nlinarith [hN0]
    nlinarith

/-- A secondary label is a label of class `secondary`, and conversely. -/
lemma gf_cls_sec_iff {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N) (m₀ : ℕ)
    (O : Finset (Fin N)) (i : Fin N) :
    cls φ t₀ Z m₀ O i = .secondary ↔ Secondary φ t₀ Z i := by
  constructor
  · intro h
    by_contra hs
    unfold cls at h
    rw [if_neg hs] at h
    split_ifs at h <;> cases h
  · intro hs
    unfold cls
    rw [if_pos hs]

/-- A label of class `medium` is a direct medium label or an additional medium label. -/
lemma gf_cls_med {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N) (m₀ : ℕ)
    (O : Finset (Fin N)) (i : Fin N) (h : cls φ t₀ Z m₀ O i = .medium) :
    DirectMedium φ t₀ Z i ∨ AddMedium φ t₀ Z m₀ O i := by
  unfold cls at h
  by_cases hs : Secondary φ t₀ Z i
  · rw [if_pos hs] at h
    cases h
  · rw [if_neg hs] at h
    by_cases hd : DirectMedium φ t₀ Z i ∨ AddMedium φ t₀ Z m₀ O i
    · exact hd
    · rw [if_neg hd] at h
      cases h

/-- A medium label that is not additional is direct. -/
lemma gf_cls_med_dir {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N) (m₀ : ℕ)
    (O : Finset (Fin N)) (i : Fin N) (h : cls φ t₀ Z m₀ O i = .medium)
    (hA : ¬ AddMedium φ t₀ Z m₀ O i) : DirectMedium φ t₀ Z i :=
  (gf_cls_med φ t₀ Z m₀ O i h).resolve_right hA

/-- Confidence decrement for the intersection of two good events (as `canon_inter_good`). -/
lemma gf_inter_good {N : ℕ} (hN : 2 ≤ N) (x : ℝ) (μ : Measure (Config N)) (G H : Set (Config N))
    (hG : SampleGood (x + 1) 1 μ G) (hH : SampleGood (x + 1) 1 μ H) :
    SampleGood x 1 μ (G ∩ H) := by
  refine ⟨hG.1.inter hH.1, ?_⟩
  rw [compl_inter]
  refine (measure_union_le _ _).trans ((add_le_add hG.2 hH.2).trans ?_)
  simp only [one_mul]
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  let p := likelihoodScale N
  have hp : 1 ≤ p := by
    unfold p likelihoodScale
    exact Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num [eta])
  have he : 2 ≤ Real.exp p := by linarith [Real.add_one_le_exp p]
  have heq : Real.exp (-(x + 1) * p) * Real.exp p = Real.exp (-x * p) := by
    rw [← Real.exp_add]; congr 1; ring
  exact (by nlinarith [mul_le_mul_of_nonneg_left he (Real.exp_pos (-(x + 1) * p)).le] :
      Real.exp (-(x + 1) * p) + Real.exp (-(x + 1) * p) ≤ Real.exp (-(x + 1) * p) * Real.exp p).trans_eq heq

end ChaosF.Proofs
