module

public import RieszChaos.ProofsB.N2.N2RowL1

/-!
# N2: the scale-uniform row `L¹` bounds of `A` and `LU`

Assembly of `RowL1Bound_n2A_LU_of_scales` over a compact shell family
`ShellMidScaleData K sc`, with the exact exponents `C₁ = L B^{1+d}` and only
the allowed `N^η` losses.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace ENNReal BigOperators

namespace RieszChaos.N2

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

theorem n2_row_L1 {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : 0 < α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {K : Set ℝ} {sc : ℝ → MidScales} (scData : ShellMidScaleData K sc)
    (hd : ∀ z ∈ K, (sc z).d ≤ 2 - α)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ z ∈ K,
      ∀ s ∈ Set.Icc 0 T,
        RowL1Bound (vlasovMeasure f s)
          (n2A α f χ ((sc z).B N) ((sc z).c N) ((sc z).nu N) ((sc z).L N) s Φ)
          (C * (N : ℝ) ^ η * midC1 (sc z) N) ∧
        RowL1Bound (vlasovMeasure f s)
          (n2LU α f χ ((sc z).B N) ((sc z).c N) ((sc z).nu N) ((sc z).L N) s Φ)
          (C * (N : ℝ) ^ η * midC1 (sc z) N) := by
  intro η hη
  set η' : ℝ := η / 2 with hη'def
  have hη' : 0 < η' := by positivity
  obtain ⟨Cv, hCv0, hvisit_all⟩ := measure_laterBall_le (α := α) (T := T) hbase hframe
  obtain ⟨Cj, hCj0, hJ⟩ := shellMidScaleData_eventually_shellJ_le scData hη'
  let C : ℝ := max 1 (2 * (Cv * 16 * Cj))
  have hC0 : 0 ≤ C := le_trans zero_le_one (le_max_left _ _)
  refine ⟨C, hC0, ?_⟩
  filter_upwards [shellMidScaleData_eventually_basic scData, hJ, eventually_ge_atTop 1]
    with N hbasicN hJN hN1
  intro z hz s hs
  obtain ⟨hBpos, hcpos, hLpos, hnupos, hcB, hBL, hL1, hnu1, h2B⟩ := hbasicN z hz
  have hd0 : 0 ≤ (sc z).d := scData.d_nonneg z hz
  have hdhalf : (sc z).d < 1 / 2 := scData.d_lt_half z hz
  have hdα : α ≤ 2 - (sc z).d := by linarith [hd z hz]
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hvisit : ∀ r ∈ profileTimeInterval T, ∀ a : ℝ, 0 < a → ∀ z' : Phase,
      (vlasovMeasure f s).real {z : Phase |
        ‖position (Φ r s z) - position (Φ r s z')‖ ≤ a} ≤ Cv * a ^ 3 :=
    fun r hr a ha z' => hvisit_all s hsprof r hr a ha z'
  have hres := RowL1Bound_n2A_LU_of_scales (f := f) (Φ := Φ)
    hα hbase hframe hχ hBpos hcpos hnupos hcB h2B hdα hd0 hdhalf hLpos hL1 hs hCv0 hvisit
  -- arithmetic: replace the shell count by its bound and absorb constants
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hNη'0 : 0 ≤ (N : ℝ) ^ η' := Real.rpow_nonneg hNpos.le η'
  have hNη0 : 0 ≤ (N : ℝ) ^ η := Real.rpow_nonneg hNpos.le η
  have hNη'le : (N : ℝ) ^ η' ≤ (N : ℝ) ^ η :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by linarith [hη])
  have hBpow0 : 0 ≤ (sc z).B N ^ (1 + (sc z).d) := Real.rpow_nonneg hBpos.le _
  have hJle : (shellJ ((sc z).B N) ((sc z).c N) : ℝ) ≤ Cj * (N : ℝ) ^ η' := by
    simpa using hJN z hz
  have hJ0 : 0 ≤ (shellJ ((sc z).B N) ((sc z).c N) : ℝ) := Nat.cast_nonneg _
  have hAconst0 : 0 ≤ 2 * (Cv * 16) := by positivity
  have hbound_le :
      2 * (Cv * 16 * (shellJ ((sc z).B N) ((sc z).c N) : ℝ) *
          (sc z).B N ^ (1 + (sc z).d)) * (sc z).L N ≤
        C * (N : ℝ) ^ η * midC1 (sc z) N := by
    have h1 : (shellJ ((sc z).B N) ((sc z).c N) : ℝ) * (sc z).B N ^ (1 + (sc z).d) ≤
        (Cj * (N : ℝ) ^ η') * (sc z).B N ^ (1 + (sc z).d) :=
      mul_le_mul_of_nonneg_right hJle hBpow0
    have h2 : 2 * (Cv * 16) *
          ((shellJ ((sc z).B N) ((sc z).c N) : ℝ) * (sc z).B N ^ (1 + (sc z).d)) ≤
        2 * (Cv * 16) * ((Cj * (N : ℝ) ^ η') * (sc z).B N ^ (1 + (sc z).d)) :=
      mul_le_mul_of_nonneg_left h1 hAconst0
    have h3 : 2 * (Cv * 16) * ((Cj * (N : ℝ) ^ η') * (sc z).B N ^ (1 + (sc z).d)) *
          (sc z).L N ≤
        C * (N : ℝ) ^ η * (sc z).B N ^ (1 + (sc z).d) * (sc z).L N := by
      have hCjle : 2 * (Cv * 16 * Cj) ≤ C := le_max_right 1 (2 * (Cv * 16 * Cj))
      have hCjle' : 2 * (Cv * 16) * Cj ≤ C := by linarith
      have hfac : 2 * (Cv * 16) * Cj * (N : ℝ) ^ η' ≤ C * (N : ℝ) ^ η := by
        calc 2 * (Cv * 16) * Cj * (N : ℝ) ^ η'
            = (2 * (Cv * 16) * Cj) * (N : ℝ) ^ η' := by ring
          _ ≤ C * (N : ℝ) ^ η' := mul_le_mul_of_nonneg_right hCjle' hNη'0
          _ ≤ C * (N : ℝ) ^ η := mul_le_mul_of_nonneg_left hNη'le hC0
      calc 2 * (Cv * 16) * ((Cj * (N : ℝ) ^ η') * (sc z).B N ^ (1 + (sc z).d)) *
            (sc z).L N
          = (2 * (Cv * 16) * Cj * (N : ℝ) ^ η') *
              (sc z).B N ^ (1 + (sc z).d) * (sc z).L N := by ring
        _ ≤ (C * (N : ℝ) ^ η) * (sc z).B N ^ (1 + (sc z).d) * (sc z).L N := by
            gcongr
        _ = C * (N : ℝ) ^ η * (sc z).B N ^ (1 + (sc z).d) * (sc z).L N := by ring
    calc 2 * (Cv * 16 * (shellJ ((sc z).B N) ((sc z).c N) : ℝ) *
            (sc z).B N ^ (1 + (sc z).d)) * (sc z).L N
        = 2 * (Cv * 16) *
            ((shellJ ((sc z).B N) ((sc z).c N) : ℝ) * (sc z).B N ^ (1 + (sc z).d)) *
            (sc z).L N := by ring
      _ ≤ 2 * (Cv * 16) *
            ((Cj * (N : ℝ) ^ η') * (sc z).B N ^ (1 + (sc z).d)) * (sc z).L N :=
          mul_le_mul_of_nonneg_right h2 hLpos.le
      _ ≤ C * (N : ℝ) ^ η * (sc z).B N ^ (1 + (sc z).d) * (sc z).L N := h3
      _ = C * (N : ℝ) ^ η * midC1 (sc z) N := by
          unfold midC1
          ring
  rcases hres with ⟨hA, hLU⟩
  constructor
  · refine ⟨hA.1, hA.2.1, fun w => ?_, fun w' => ?_⟩
    · exact (hA.2.2.1 w).trans hbound_le
    · exact (hA.2.2.2 w').trans hbound_le
  · refine ⟨hLU.1, hLU.2.1, fun w => ?_, fun w' => ?_⟩
    · exact (hLU.2.2.1 w).trans hbound_le
    · exact (hLU.2.2.2 w').trans hbound_le

end RieszChaos.N2
