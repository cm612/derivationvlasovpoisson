module

public import RieszChaos.ProofsB.CutBIII.PB.IntegralDeriv
public import RieszChaos.ProofsB.S5.S5Background
public import RieszChaos.ProofsB.S5.S5Induction
public import RieszChaos.ProofsB.S5.S5Core

/-!
# Base-time interval, continuity in the offset, and derivative helpers

The base-time interval `m1Gap T H = [0, T + (1-H)/2]` stays inside
`profileTimeInterval T` and has `σ + r < T+1` for `r ∈ [0,H]`, `H < 1`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology InnerProductSpace

namespace RieszChaos.ProofsB.CutBIII.PB

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11

noncomputable def m1Gap (T H : ℝ) : Set ℝ := Set.Icc (0 : ℝ) (T + (1 - H) / 2)

lemma m1Gap_convex (T H : ℝ) : Convex ℝ (m1Gap T H) := convex_Icc _ _

lemma m1Gap_subset_profile {T H : ℝ} (hH0 : 0 ≤ H) (hH1 : H ≤ 1) :
    m1Gap T H ⊆ profileTimeInterval T := by
  intro x hx
  refine ⟨hx.1, ?_⟩
  have hx2 : x ≤ T + (1 - H) / 2 := hx.2
  have hhalf : (1 - H) / 2 ≤ 1 := by linarith
  linarith

lemma m1Gap_add_mem {T H σ r : ℝ} (hσ : σ ∈ m1Gap T H)
    (hr : r ∈ Set.Icc (0 : ℝ) H) (hH1 : H ≤ 1) :
    σ + r ∈ profileTimeInterval T := by
  refine ⟨by linarith [hσ.1, hr.1], ?_⟩
  have hσ2 : σ ≤ T + (1 - H) / 2 := hσ.2
  have hr2 : r ≤ H := hr.2
  have hhalf : (1 - H) / 2 + H ≤ 1 := by linarith
  linarith

lemma m1Gap_mem_nhdsWithin {T H s : ℝ} (hT : 0 < T) (hH0 : 0 ≤ H) (hH1 : H < 1)
    (hs : s ∈ Set.Icc (0 : ℝ) T) :
    m1Gap T H ∈ 𝓝[profileTimeInterval T] s := by
  have hbound_pos : 0 < (1 - H) / 2 := by linarith
  let U : Set ℝ := Set.Iio (T + (1 - H) / 2)
  have hUopen : IsOpen U := isOpen_Iio
  have hsU : s ∈ U := by
    simp only [U, Set.mem_Iio]
    linarith [hs.2, hbound_pos]
  have hsub : U ∩ profileTimeInterval T ⊆ m1Gap T H := by
    intro x hx
    exact ⟨hx.2.1, le_of_lt hx.1⟩
  exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨U, hUopen.mem_nhds hsU, hsub⟩

lemma m1Gap_uniqueDiff {T H σ : ℝ} (hT : 0 < T) (hH0 : 0 ≤ H) (hH1 : H < 1)
    (hσ : σ ∈ m1Gap T H) : UniqueDiffWithinAt ℝ (m1Gap T H) σ := by
  have hpos : (0 : ℝ) < T + (1 - H) / 2 := by
    have : 0 < (1 - H) / 2 := by linarith
    linarith
  exact (uniqueDiffOn_Icc (a := (0 : ℝ)) (b := T + (1 - H) / 2) hpos) σ hσ

/-- Continuity in the offset of background iterates on the enlarged base-time
interval. -/
lemma m1_continuousOn_backgroundPath_S
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hT : 0 < T) (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) (hN2 : 2 ≤ N) (n : ℕ) (i j : Fin N) (Z : Config N) :
    ∀ t : ℕ, ∀ k : Fin N, ∀ σ ∈ m1Gap T (signH row N),
      ContinuousOn
        (fun r : ℝ => backgroundPath α χ row Φ n σ N i j t k r Z)
        (Set.Icc (0 : ℝ) (signH row N)) := by
  have hHpos : 0 < signH row N := signH_pos'' row hN
  have hHle : signH row N ≤ 1 := signH_le_one'' row hrow hN
  have hHlt : signH row N < 1 := signH_lt_one_of_two_le row hrow hN2
  intro t
  induction t with
  | zero =>
      intro k σ hσ
      have hσP : σ ∈ profileTimeInterval T :=
        m1Gap_subset_profile hHpos.le hHle hσ
      have hσH : σ + signH row N ≤ T + 1 :=
        (m1Gap_add_mem hσ ⟨hHpos.le, le_rfl⟩ hHle).2
      simpa [backgroundPath] using
        m1_continuousOn_independentPath_S hΦ hσP hσH hT (Z k)
  | succ t ih =>
      intro k σ hσ
      have hσP : σ ∈ profileTimeInterval T :=
        m1Gap_subset_profile hHpos.le hHle hσ
      have hσH : σ + signH row N ≤ T + 1 :=
        (m1Gap_add_mem hσ ⟨hHpos.le, le_rfl⟩ hHle).2
      by_cases hk : k ∈ predictionIndexSet i j
      · let lval : ℝ := if (t + 1 = n) then signBPrime row N else signB row N
        let rhs : ℝ → Pos := fun r => ((N : ℝ)⁻¹) • ∑ p' ∈ predictionOmitIndex k i j,
          predictionQ α χ row N lval
            (position (backgroundPath α χ row Φ n σ N i j t k r Z -
              backgroundPath α χ row Φ n σ N i j t p' r Z))
            (velocity (backgroundPath α χ row Φ n σ N i j t k r Z -
              backgroundPath α χ row Φ n σ N i j t p' r Z))
        have hrhs : ContinuousOn rhs (Set.Icc (0 : ℝ) (signH row N)) := by
          refine continuousOn_smul_const_fun ?_ ((N : ℝ)⁻¹)
          refine continuousOn_finsetSum _ (fun p' _ => ?_)
          exact continuousOn_predictionQ_comp hχ ((ih k σ hσ).sub (ih p' σ hσ))
        have hcont := continuousOn_integralUpdate rhs (Z k) hHpos.le hrhs
        refine hcont.congr ?_
        intro r hr
        simpa [rhs, lval] using (backgroundPath_succ_eq_of_mem (α := α) (n := n)
          (s := σ) (Φ := Φ) χ row hk t r Z)
      · have hcont := m1_continuousOn_independentPath_S hΦ hσP hσH hT (Z k)
        refine hcont.congr ?_
        intro r hr
        simpa using (backgroundPath_succ_eq_of_not_mem (α := α) (n := n)
          (s := σ) (Φ := Φ) χ row hk t r Z)

lemma m1_continuousOn_testedPath_S
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hT : 0 < T) (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) (hN2 : 2 ≤ N) (n : ℕ) (i j start : Fin N) (Z : Config N) :
    ∀ t : ℕ, ∀ σ ∈ m1Gap T (signH row N),
      ContinuousOn
        (fun r : ℝ => testedPath α χ row Φ n σ N i j start t r Z)
        (Set.Icc (0 : ℝ) (signH row N)) := by
  have hHpos : 0 < signH row N := signH_pos'' row hN
  have hHle : signH row N ≤ 1 := signH_le_one'' row hrow hN
  intro t
  induction t with
  | zero =>
      intro σ hσ
      have hσP : σ ∈ profileTimeInterval T :=
        m1Gap_subset_profile hHpos.le hHle hσ
      have hσH : σ + signH row N ≤ T + 1 :=
        (m1Gap_add_mem hσ ⟨hHpos.le, le_rfl⟩ hHle).2
      simpa [testedPath] using
        m1_continuousOn_independentPath_S hΦ hσP hσH hT (Z start)
  | succ t ih =>
      intro σ hσ
      let rhs : ℝ → Pos := fun r => ((N : ℝ)⁻¹) • ∑ k ∈ predictionIndexSet i j,
        predictionQ α χ row N (signB row N)
          (position (testedPath α χ row Φ n σ N i j start t r Z -
            backgroundPath α χ row Φ n σ N i j n k r Z))
          (velocity (testedPath α χ row Φ n σ N i j start t r Z -
            backgroundPath α χ row Φ n σ N i j n k r Z))
      have hrhs : ContinuousOn rhs (Set.Icc (0 : ℝ) (signH row N)) := by
        refine continuousOn_smul_const_fun ?_ ((N : ℝ)⁻¹)
        refine continuousOn_finsetSum _ (fun k _ => ?_)
        exact continuousOn_predictionQ_comp hχ
          ((ih σ hσ).sub (m1_continuousOn_backgroundPath_S hT hΦ hχ hrow hN hN2
            n i j Z n k σ hσ))
      have hcont := continuousOn_integralUpdate rhs (Z start) hHpos.le hrhs
      refine hcont.congr ?_
      intro r hr
      exact testedPath_succ_eq α χ row Φ n σ N i j start t r Z

end RieszChaos.ProofsB.CutBIII.PB
