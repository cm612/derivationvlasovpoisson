module

public import RieszChaos.ProofsB.N2.N2RowL2

/-!
# N2: scale-uniform row `L²` bounds for `A` and `LU`

Assembly of `RowL2Bound_n2A_LU_of_scales` over a compact shell family,
with the exact exponent `C₂ = √L B^d` and only the allowed `N^η` losses.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace ENNReal BigOperators

namespace RieszChaos.N2

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

lemma RowL2Bound.mono {μ : Measure Phase} {F : Phase → Phase → Pos} {b b' : ℝ}
    (h : RowL2Bound μ F b) (hbb : b ≤ b') : RowL2Bound μ F b' := by
  rcases h with ⟨h1, h2, h3, h4⟩
  exact ⟨h1, h2, fun w => (h3 w).trans hbb, fun w' => (h4 w').trans hbb⟩

/-- Eventual uniform smallness of `L` for a compact shell family. -/
lemma shellMidScaleData_eventually_L_le {K : Set ℝ} {sc : ℝ → MidScales}
    (scData : ShellMidScaleData K sc) {u : ℝ} (hu : 0 < u) :
    ∀ᶠ N : ℕ in atTop, ∀ z ∈ K, (sc z).L N ≤ u := by
  have hδ : 0 < scData.delta := scData.delta_pos
  obtain ⟨CLh, hCLh0, hCLh⟩ := scData.L_little_h
  obtain ⟨Ch, hCh0, hCh⟩ := scData.h_little
  have hsmall : ∀ᶠ N : ℕ in atTop,
      (CLh + 1) * (Ch + 1) * (N : ℝ) ^ (-(scData.delta + scData.delta)) ≤ u :=
    eventually_scale_lt_one (add_pos hδ hδ) (by positivity) hu
  filter_upwards [hsmall, hCLh, hCh, scData.positive_lengths, eventually_ge_atTop 1]
    with N hsm hLh hh hpos hN1
  intro z hz
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hNpow0 : 0 ≤ (N : ℝ) ^ (-scData.delta) := Real.rpow_nonneg hNpos.le _
  have hhpos : 0 ≤ (sc z).h N := (hpos z hz).2.1.le
  have hL := hLh z hz
  have hh' := hh z hz
  simp only [mul_one] at hh'
  have hLle : (sc z).L N ≤
      (CLh + 1) * (N : ℝ) ^ (-scData.delta) * (sc z).h N := by
    calc (sc z).L N ≤ CLh * (N : ℝ) ^ (-scData.delta) * (sc z).h N := hL
      _ ≤ (CLh + 1) * (N : ℝ) ^ (-scData.delta) * (sc z).h N := by
          refine mul_le_mul_of_nonneg_right ?_ hhpos
          exact mul_le_mul_of_nonneg_right (by linarith) hNpow0
  have hhle : (sc z).h N ≤ (Ch + 1) * (N : ℝ) ^ (-scData.delta) := by
    calc (sc z).h N ≤ Ch * (N : ℝ) ^ (-scData.delta) := hh'
      _ ≤ (Ch + 1) * (N : ℝ) ^ (-scData.delta) :=
          mul_le_mul_of_nonneg_right (by linarith) hNpow0
  have hbound : (sc z).L N ≤
      (CLh + 1) * (Ch + 1) * (N : ℝ) ^ (-(scData.delta + scData.delta)) := by
    calc (sc z).L N
        ≤ (CLh + 1) * (N : ℝ) ^ (-scData.delta) * (sc z).h N := hLle
      _ ≤ (CLh + 1) * (N : ℝ) ^ (-scData.delta) *
            ((Ch + 1) * (N : ℝ) ^ (-scData.delta)) := by
          refine mul_le_mul_of_nonneg_left hhle ?_
          exact mul_nonneg (by linarith) hNpow0
      _ = (CLh + 1) * (Ch + 1) *
            ((N : ℝ) ^ (-scData.delta) * (N : ℝ) ^ (-scData.delta)) := by ring
      _ = (CLh + 1) * (Ch + 1) *
            (N : ℝ) ^ (-(scData.delta + scData.delta)) := by
          rw [← Real.rpow_add hNpos]
          congr 3
          ring
  exact hbound.trans hsm

theorem n2_row_L2 {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : 0 < α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {K : Set ℝ} {sc : ℝ → MidScales} (scData : ShellMidScaleData K sc)
    (hd : ∀ z ∈ K, (sc z).d ≤ 2 - α)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ z ∈ K,
      ∀ s ∈ Set.Icc 0 T,
        RowL2Bound (vlasovMeasure f s)
          (n2A α f χ ((sc z).B N) ((sc z).c N) ((sc z).nu N) ((sc z).L N) s Φ)
          (C * (N : ℝ) ^ η * midC2 (sc z) N) ∧
        RowL2Bound (vlasovMeasure f s)
          (n2LU α f χ ((sc z).B N) ((sc z).c N) ((sc z).nu N) ((sc z).L N) s Φ)
          (C * (N : ℝ) ^ η * midC2 (sc z) N) := by
  intro η hη
  set η' : ℝ := η / 2 with hη'def
  have hη' : 0 < η' := by positivity
  obtain ⟨Cv, hCv0, hvisit_all⟩ := measure_laterBall_le (α := α) (T := T) hbase hframe
  obtain ⟨Cd, hCd0, u₀, hu₀pos, hu₀le1, hdbl_all⟩ :=
    doubleTime_relPos_pair_le (f := f) (Φ := Φ) hbase hframe
  obtain ⟨Cj, hCj0, hJ⟩ := shellMidScaleData_eventually_shellJ_le scData hη'
  let Kconst : ℝ := 2 * (3 * Cd * 32 * Cj ^ 2 + (Cv * 16 * Cj) ^ 2)
  have hK0 : 0 ≤ Kconst := by
    dsimp only [Kconst]; positivity
  let C : ℝ := max 1 (Real.sqrt Kconst)
  have hC0 : 0 ≤ C := le_trans zero_le_one (le_max_left _ _)
  refine ⟨C, hC0, ?_⟩
  filter_upwards [shellMidScaleData_eventually_basic scData, hJ,
    shellMidScaleData_eventually_L_le scData hu₀pos, eventually_ge_atTop 1]
    with N hbasic hJN hLu0N hN1
  intro z hz s hs
  obtain ⟨hBpos, hcpos, hLpos, hnupos, hcB, hBL, hL1, hnu1, h2B⟩ := hbasic z hz
  have hB1 : (sc z).B N ≤ 1 := by linarith
  have hd0 : 0 ≤ (sc z).d := scData.d_nonneg z hz
  have hdhalf : (sc z).d < 1 / 2 := scData.d_lt_half z hz
  have hdα : α ≤ 2 - (sc z).d := by linarith [hd z hz]
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hvisit : ∀ r ∈ profileTimeInterval T, ∀ a : ℝ, 0 < a → ∀ z' : Phase,
      (vlasovMeasure f s).real {z : Phase |
        ‖position (Φ r s z) - position (Φ r s z')‖ ≤ a} ≤ Cv * a ^ 3 :=
    fun r hr a ha z' => hvisit_all s hsprof r hr a ha z'
  have hdbl : ∀ p : Phase, ∀ j : ℕ, 0 < shellA ((sc z).B N) j →
      shellA ((sc z).B N) j ≤ 1 →
      ∫ u in (0:ℝ)..(sc z).L N, ∫ u' in (0:ℝ)..(sc z).L N,
        (vlasovMeasure f s).real {x : Phase |
          ‖relPos Φ (s + u) s x p‖ ≤ shellA ((sc z).B N) j ∧
          ‖relPos Φ (s + u') s x p‖ ≤ shellA ((sc z).B N) j} ∂volume ∂volume
        ≤ 3 * Cd * (sc z).L N * (shellA ((sc z).B N) j) ^ 4 := by
    intro p j haj ha1
    exact hdbl_all s hs ((sc z).L N) hLpos (hLu0N z hz) p (shellA ((sc z).B N) j) haj ha1
  let Jz : ℕ := shellJ ((sc z).B N) ((sc z).c N)
  let Bndz : ℝ := Real.sqrt (2 * (3 * Cd * (sc z).L N * 32 * (Jz : ℝ) ^ 2 *
    (sc z).B N ^ (2 * (sc z).d) +
      (Cv * 16 * (Jz : ℝ) * (sc z).B N ^ (1 + (sc z).d) * (sc z).L N) ^ 2))
  have hres := RowL2Bound_n2A_LU_of_scales (f := f) (Φ := Φ)
    hα hbase hframe hχ hBpos hcpos hnupos hcB h2B hdα hd0 hdhalf hLpos hL1 hs
    hCv0 hCd0 hvisit hdbl
  have hres' : RowL2Bound (vlasovMeasure f s)
        (n2A α f χ ((sc z).B N) ((sc z).c N) ((sc z).nu N) ((sc z).L N) s Φ) Bndz ∧
      RowL2Bound (vlasovMeasure f s)
        (n2LU α f χ ((sc z).B N) ((sc z).c N) ((sc z).nu N) ((sc z).L N) s Φ) Bndz := by
    simpa only [Bndz, Jz] using hres
  -- arithmetic: `Bndz ≤ C * N^η * midC2`
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hNη'0 : 0 ≤ (N : ℝ) ^ η' := Real.rpow_nonneg hNpos.le η'
  have hNη'le : (N : ℝ) ^ η' ≤ (N : ℝ) ^ η :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by linarith [hη])
  have hJle : (Jz : ℝ) ≤ Cj * (N : ℝ) ^ η' := by
    simpa [Jz] using hJN z hz
  have hJ0 : 0 ≤ (Jz : ℝ) := Nat.cast_nonneg _
  have hBpow0 : 0 ≤ (sc z).B N ^ (2 * (sc z).d) := Real.rpow_nonneg hBpos.le _
  have hJ2le : (Jz : ℝ) ^ 2 ≤ (Cj * (N : ℝ) ^ η') ^ 2 :=
    pow_le_pow_left₀ hJ0 hJle 2
  have hN2η : (N : ℝ) ^ η = (N : ℝ) ^ η' * (N : ℝ) ^ η' := by
    rw [← Real.rpow_add hNpos]
    congr 1
    dsimp only [η']; ring
  have hmidC2_nonneg : 0 ≤ midC2 (sc z) N := by
    unfold midC2
    positivity
  have hmidC2_sq : (midC2 (sc z) N) ^ 2 = (sc z).L N * (sc z).B N ^ (2 * (sc z).d) := by
    unfold midC2
    rw [mul_pow, Real.sq_sqrt hLpos.le]
    congr 1
    rw [sq, ← Real.rpow_add hBpos]
    congr 1
    ring
  have hBLsq_le : ((sc z).B N) ^ 2 * (sc z).L N ≤ 1 := by
    have hBsq : ((sc z).B N) ^ 2 ≤ 1 := by
      nlinarith [hBpos.le, hB1, sq_nonneg ((sc z).B N)]
    nlinarith [hBsq, hLpos.le, hL1, sq_nonneg ((sc z).B N)]
  have hcent_term_le :
      (Cv * 16 * (Jz : ℝ) * (sc z).B N ^ (1 + (sc z).d) * (sc z).L N) ^ 2 ≤
        (Cv * 16 * Cj) ^ 2 * (N : ℝ) ^ η * ((sc z).B N ^ (2 * (sc z).d) * (sc z).L N) := by
    have h1 : (Jz : ℝ) * (sc z).B N ^ (1 + (sc z).d) * (sc z).L N ≤
        (Cj * (N : ℝ) ^ η') * (sc z).B N ^ (1 + (sc z).d) * (sc z).L N := by
      gcongr
    have h2 : (Cv * 16 * (Jz : ℝ) * (sc z).B N ^ (1 + (sc z).d) * (sc z).L N) ^ 2 ≤
        (Cv * 16 * Cj * (N : ℝ) ^ η' * (sc z).B N ^ (1 + (sc z).d) * (sc z).L N) ^ 2 := by
      have hCv16 : 0 ≤ Cv * 16 := by positivity
      have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (Jz : ℝ) *
        (sc z).B N ^ (1 + (sc z).d) * (sc z).L N) h1 2
      -- multiply by constant squared
      have hEq1 : (Cv * 16 * (Jz : ℝ) * (sc z).B N ^ (1 + (sc z).d) * (sc z).L N) ^ 2 =
          (Cv * 16) ^ 2 * ((Jz : ℝ) * (sc z).B N ^ (1 + (sc z).d) * (sc z).L N) ^ 2 := by ring
      have hEq2 : (Cv * 16 * Cj * (N : ℝ) ^ η' * (sc z).B N ^ (1 + (sc z).d) * (sc z).L N) ^ 2 =
          (Cv * 16) ^ 2 * (Cj * (N : ℝ) ^ η' * (sc z).B N ^ (1 + (sc z).d) * (sc z).L N) ^ 2 := by ring
      rw [hEq1, hEq2]
      exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    have hB1d0 : 0 ≤ (sc z).B N ^ (1 + (sc z).d) := Real.rpow_nonneg hBpos.le _
    have h3 : (Cv * 16 * Cj * (N : ℝ) ^ η' * (sc z).B N ^ (1 + (sc z).d) * (sc z).L N) ^ 2 =
        (Cv * 16 * Cj) ^ 2 * ((N : ℝ) ^ η') ^ 2 *
          ((sc z).B N ^ (1 + (sc z).d)) ^ 2 * ((sc z).L N) ^ 2 := by ring
    -- bound `B^{2+2d} L^2 = B^{2d} L * (B^2 L) ≤ B^{2d} L`
    have hpow_eq : ((sc z).B N ^ (1 + (sc z).d)) ^ 2 *
        ((sc z).L N) ^ 2 = ((sc z).B N ^ (2 * (sc z).d) * (sc z).L N) *
          (((sc z).B N) ^ 2 * (sc z).L N) := by
      have hA : ((sc z).B N ^ (1 + (sc z).d)) ^ 2 =
          (sc z).B N ^ (2 + 2 * (sc z).d) := by
        rw [sq, ← Real.rpow_add hBpos]
        congr 1
        ring
      have hB' : (sc z).B N ^ (2 + 2 * (sc z).d) =
          (sc z).B N ^ (2 * (sc z).d) * (sc z).B N ^ (2 : ℝ) := by
        rw [show 2 + 2 * (sc z).d = 2 * (sc z).d + 2 by ring,
          Real.rpow_add hBpos]
      have hB2 : (sc z).B N ^ (2 : ℝ) = ((sc z).B N) ^ 2 := Real.rpow_natCast _ 2
      rw [hA, hB', hB2]
      ring
    have hfactor0 : 0 ≤ (sc z).B N ^ (2 * (sc z).d) * (sc z).L N :=
      mul_nonneg hBpow0 hLpos.le
    have hlast : ((sc z).B N ^ (1 + (sc z).d)) ^ 2 * ((sc z).L N) ^ 2 ≤
        (sc z).B N ^ (2 * (sc z).d) * (sc z).L N := by
      rw [hpow_eq]
      exact mul_le_of_le_one_right hfactor0 hBLsq_le
    calc (Cv * 16 * (Jz : ℝ) * (sc z).B N ^ (1 + (sc z).d) * (sc z).L N) ^ 2
        ≤ (Cv * 16 * Cj * (N : ℝ) ^ η' * (sc z).B N ^ (1 + (sc z).d) * (sc z).L N) ^ 2 := h2
      _ = (Cv * 16 * Cj) ^ 2 * ((N : ℝ) ^ η') ^ 2 *
            (((sc z).B N ^ (1 + (sc z).d)) ^ 2 * ((sc z).L N) ^ 2) := by ring
      _ ≤ (Cv * 16 * Cj) ^ 2 * ((N : ℝ) ^ η') ^ 2 *
            ((sc z).B N ^ (2 * (sc z).d) * (sc z).L N) := by
          refine mul_le_mul_of_nonneg_left hlast ?_
          positivity
      _ = (Cv * 16 * Cj) ^ 2 * (N : ℝ) ^ η *
            ((sc z).B N ^ (2 * (sc z).d) * (sc z).L N) := by
          rw [hN2η]
          ring
  have hraw_term_le :
      3 * Cd * (sc z).L N * 32 * (Jz : ℝ) ^ 2 * (sc z).B N ^ (2 * (sc z).d) ≤
        3 * Cd * 32 * Cj ^ 2 * (N : ℝ) ^ η *
          ((sc z).B N ^ (2 * (sc z).d) * (sc z).L N) := by
    calc 3 * Cd * (sc z).L N * 32 * (Jz : ℝ) ^ 2 * (sc z).B N ^ (2 * (sc z).d)
        ≤ 3 * Cd * (sc z).L N * 32 * (Cj * (N : ℝ) ^ η') ^ 2 *
            (sc z).B N ^ (2 * (sc z).d) := by
          have hC0' : 0 ≤ 3 * Cd * (sc z).L N * 32 * (sc z).B N ^ (2 * (sc z).d) := by positivity
          have := mul_le_mul_of_nonneg_left hJ2le hC0'
          nlinarith
      _ = 3 * Cd * 32 * Cj ^ 2 * (N : ℝ) ^ η *
            ((sc z).B N ^ (2 * (sc z).d) * (sc z).L N) := by
          rw [hN2η]
          ring
  have hBnd_sq_le : Bndz ^ 2 ≤ Kconst *
      ((N : ℝ) ^ η' * midC2 (sc z) N) ^ 2 := by
    have hexpr_nonneg : 0 ≤ 2 * (3 * Cd * (sc z).L N * 32 * (Jz : ℝ) ^ 2 *
        (sc z).B N ^ (2 * (sc z).d) +
          (Cv * 16 * (Jz : ℝ) * (sc z).B N ^ (1 + (sc z).d) * (sc z).L N) ^ 2) := by
      apply mul_nonneg (by norm_num)
      apply add_nonneg
      · positivity
      · exact sq_nonneg _
    have hBnd_sq : Bndz ^ 2 = 2 * (3 * Cd * (sc z).L N * 32 * (Jz : ℝ) ^ 2 *
        (sc z).B N ^ (2 * (sc z).d) +
          (Cv * 16 * (Jz : ℝ) * (sc z).B N ^ (1 + (sc z).d) * (sc z).L N) ^ 2) := by
      dsimp only [Bndz]
      exact Real.sq_sqrt hexpr_nonneg
    have hT_sq : ((N : ℝ) ^ η' * midC2 (sc z) N) ^ 2 =
        (N : ℝ) ^ η * ((sc z).B N ^ (2 * (sc z).d) * (sc z).L N) := by
      rw [mul_pow, hmidC2_sq, hN2η]
      ring
    rw [hBnd_sq, hT_sq]
    have hsum_le :
        3 * Cd * (sc z).L N * 32 * (Jz : ℝ) ^ 2 * (sc z).B N ^ (2 * (sc z).d) +
          (Cv * 16 * (Jz : ℝ) * (sc z).B N ^ (1 + (sc z).d) * (sc z).L N) ^ 2 ≤
        (3 * Cd * 32 * Cj ^ 2 + (Cv * 16 * Cj) ^ 2) * (N : ℝ) ^ η *
          ((sc z).B N ^ (2 * (sc z).d) * (sc z).L N) := by
      linarith [hraw_term_le, hcent_term_le]
    calc 2 * (3 * Cd * (sc z).L N * 32 * (Jz : ℝ) ^ 2 * (sc z).B N ^ (2 * (sc z).d) +
          (Cv * 16 * (Jz : ℝ) * (sc z).B N ^ (1 + (sc z).d) * (sc z).L N) ^ 2)
        ≤ 2 * ((3 * Cd * 32 * Cj ^ 2 + (Cv * 16 * Cj) ^ 2) * (N : ℝ) ^ η *
          ((sc z).B N ^ (2 * (sc z).d) * (sc z).L N)) :=
            mul_le_mul_of_nonneg_left hsum_le (by norm_num)
      _ = Kconst * ((N : ℝ) ^ η * ((sc z).B N ^ (2 * (sc z).d) * (sc z).L N)) := by
          dsimp only [Kconst]; ring
  have hBnd_le : Bndz ≤ C * (N : ℝ) ^ η * midC2 (sc z) N := by
    have hT0 : 0 ≤ (N : ℝ) ^ η' * midC2 (sc z) N := mul_nonneg hNη'0 hmidC2_nonneg
    have hsqrt_le : Bndz ≤ Real.sqrt Kconst * ((N : ℝ) ^ η' * midC2 (sc z) N) := by
      have h1 : Bndz = Real.sqrt (Bndz ^ 2) := (Real.sqrt_sq (Real.sqrt_nonneg _)).symm
      rw [h1]
      refine (Real.sqrt_le_sqrt hBnd_sq_le).trans ?_
      rw [Real.sqrt_mul hK0, Real.sqrt_sq hT0]
    have hsqrt0 : 0 ≤ Real.sqrt Kconst := Real.sqrt_nonneg _
    have hple : Real.sqrt Kconst * ((N : ℝ) ^ η' * midC2 (sc z) N) ≤
        C * ((N : ℝ) ^ η * midC2 (sc z) N) := by
      have hsqrt_le_C : Real.sqrt Kconst ≤ C := le_max_right _ _
      have hNle : (N : ℝ) ^ η' * midC2 (sc z) N ≤ (N : ℝ) ^ η * midC2 (sc z) N :=
        mul_le_mul_of_nonneg_right hNη'le hmidC2_nonneg
      calc Real.sqrt Kconst * ((N : ℝ) ^ η' * midC2 (sc z) N)
          ≤ C * ((N : ℝ) ^ η' * midC2 (sc z) N) :=
            mul_le_mul_of_nonneg_right hsqrt_le_C hT0
        _ ≤ C * ((N : ℝ) ^ η * midC2 (sc z) N) :=
            mul_le_mul_of_nonneg_left hNle hC0
    calc Bndz ≤ Real.sqrt Kconst * ((N : ℝ) ^ η' * midC2 (sc z) N) := hsqrt_le
      _ ≤ C * ((N : ℝ) ^ η * midC2 (sc z) N) := hple
      _ = C * (N : ℝ) ^ η * midC2 (sc z) N := by ring
  have hfin := hres'
  constructor
  · exact hfin.1.mono hBnd_le
  · exact hfin.2.mono hBnd_le

end RieszChaos.N2
