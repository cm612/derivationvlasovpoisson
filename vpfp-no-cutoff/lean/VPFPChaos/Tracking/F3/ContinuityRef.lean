module

public import VPFPChaos.Tracking.F3.PathContinuous
public import VPFPChaos.Tracking.RefData

/-!
# Block F3: time continuity of `c_i` under `RefData` plus a time-Hölder field

`F3/PathContinuous.lean` proves `trkF3_c_continuousOn` for `IsData`, extracting the time
modulus of `E` from `trkS3Holder_proved`.  Under the repaired `trkP3_RefData` only the
defect bound is available (see `F3_INTERFACE_AUDIT.md`), so this file states and proves
the same continuity lemma with an explicit uniform `1/4`-Hölder time modulus of `E`
(the minimal repair), and the pointwise spatial continuity lemma for `RefData`.

Main declarations: `trkF3_c_continuousOn_of_refdata`,
`trkF3_E_continuous_space_of_refdata`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.F3

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.A1
open VPFPChaos.Tracking.A4
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- Time continuity of `c_i(s)` along a solution of `trkF1_IsSolN`, under `RefData`
and an explicit time-Hölder field for `E`. -/
lemma trkF3_c_continuousOn_of_refdata
    (T C0 m κ : ℝ) (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    {φ : Pos → ℝ} (hφ : trkF1_Mollifier φ) {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    {N n : ℕ} {C₀' : ℝ} (hData : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ)
    (CS : ℝ) (hCS : 0 ≤ CS)
    (hTime : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos,
      ‖E s x - E t x‖ ≤ CS * |s - t| ^ (1 / 4 : ℝ))
    (hN : 2 ≤ N) {b M0 : ℝ} {z0 : Config n} {w : Noise n} {Z : ℝ → Config n}
    (hZs : trkF1_IsSolN N ν T z0 w Z) (i : Fin n) :
    ContinuousOn (fun s : ℝ => trkF1_c φ (trkF1_a N) N E Z s i) (Icc (0 : ℝ) T) := by
  have hC0nn : 0 ≤ C0 := by
    have h := hData.field_le 0 ⟨le_rfl, hT.le⟩ 0
    exact (norm_nonneg _).trans h
  have hapos : 0 < trkF1_a N := VPFPChaos.Tracking.F2.trkF2_a_pos N hN
  have hKacont : Continuous (trkF1_Ka φ (trkF1_a N)) :=
    trkF3_Ka_continuous φ hφ hapos
  have hposcont : ∀ j : Fin n,
      ContinuousOn (fun s : ℝ => (Z s j).1) (Icc (0 : ℝ) T) := by
    intro j
    have h := (continuous_fst.comp (continuous_apply j : Continuous (fun z : Config n => z j))).comp_continuousOn hZs.continuousOn
    simpa [Function.comp_def] using h
  have hsumcont : ContinuousOn (fun s : ℝ => ∑ j : Fin n,
      trkF1_Ka φ (trkF1_a N) ((Z s i).1 - (Z s j).1)) (Icc (0 : ℝ) T) := by
    refine trkF3_continuousOn_finset_sum (ι := Fin n) Finset.univ fun j _ => ?_
    exact hKacont.comp_continuousOn ((hposcont i).sub (hposcont j))
  have hEcont : ContinuousOn (fun s : ℝ => E s (Z s i).1) (Icc (0 : ℝ) T) :=
    trkF3_E_comp_continuousOn (E := E) (X := fun s => (Z s i).1)
      (hposcont i) hCS hC0nn hTime (hData.field_lip)
  have hscale : ContinuousOn (fun s : ℝ =>
      (N : ℝ)⁻¹ • ∑ j : Fin n, trkF1_Ka φ (trkF1_a N) ((Z s i).1 - (Z s j).1))
        (Icc (0 : ℝ) T) :=
    hsumcont.const_smul (N : ℝ)⁻¹
  have hcont : ContinuousOn (fun s : ℝ =>
      (N : ℝ)⁻¹ • ∑ j : Fin n, trkF1_Ka φ (trkF1_a N) ((Z s i).1 - (Z s j).1)
        - E s (Z s i).1) (Icc (0 : ℝ) T) :=
    hscale.sub hEcont
  have hfun : (fun s : ℝ => trkF1_c φ (trkF1_a N) N E Z s i) =
      fun s : ℝ => (N : ℝ)⁻¹ • ∑ j : Fin n,
        trkF1_Ka φ (trkF1_a N) ((Z s i).1 - (Z s j).1) - E s (Z s i).1 := by
    funext s
    unfold trkF1_c trkF1_D
    rfl
  rw [hfun]
  exact hcont


/-- The reference field at a fixed time is continuous in space. -/
lemma trkF3_E_continuous_space_of_refdata
    {T C0 m κ ν C₀' : ℝ} {N : ℕ} {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {E : ℝ → Pos → Pos} {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hData : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    Continuous (fun x : Pos => E t x) := by
  have hC0nn : 0 ≤ C0 := by
    have h := hData.field_le 0 ⟨le_rfl, (show 0 ≤ T from ht.1.trans ht.2)⟩ 0
    exact (norm_nonneg _).trans h
  let M : ℝ := max C0 0 + 1
  have hMpos : 0 < M := by
    dsimp [M]
    have : 0 ≤ max C0 0 := le_max_right _ _
    linarith
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε / M, by positivity, fun y hy => ?_⟩
  rw [dist_eq_norm]
  have hlip := hData.field_lip t ht y x
  have hMle : C0 ≤ M := by
    dsimp [M]
    have : C0 ≤ max C0 0 := le_max_left _ _
    linarith
  have hbound : ‖E t y - E t x‖ ≤ M * ‖y - x‖ := by
    calc ‖E t y - E t x‖ ≤ C0 * ‖y - x‖ := hlip
      _ ≤ M * ‖y - x‖ := mul_le_mul_of_nonneg_right hMle (norm_nonneg _)
  have hylt : ‖y - x‖ < ε / M := by
    simpa [dist_eq_norm] using hy
  have hmul : M * ‖y - x‖ < ε := by
    have := mul_lt_mul_of_pos_left hylt hMpos
    calc M * ‖y - x‖ < M * (ε / M) := this
      _ = ε := by field_simp [hMpos.ne']
  exact lt_of_le_of_lt hbound hmul

end VPFPChaos.Tracking.F3
