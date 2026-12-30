module

public import RieszChaos.ProofsB.N2Deriv.N2DerivRowEstimates

/-!
# N2: the uniform velocity-derivative row bound for `A`

Assembly of the `L² B^d` row and column bounds over a compact shell family
`ShellMidScaleData K sc`, with arbitrary `N^η` losses.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace ENNReal BigOperators

namespace RieszChaos.N2

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

/-- Absorbing `ν ≤ 1` and `B ≤ L` turns the raw phase bound into the
`L² B^d` shell constant. -/
lemma derivRowPhaseBound_le_shell {P Q B c d ν L Cv Cbox Bv : ℝ}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hB : 0 < B) (hν : 0 < ν) (hν1 : ν ≤ 1)
    (hCv : 0 ≤ Cv) (hCbox : 0 ≤ Cbox) (hBv : 0 ≤ Bv) (hBL : B ≤ L) :
    derivRowPhaseBound P Q B c d ν L Cv Cbox Bv ≤
      ((32 / 3) * P * Cv + 432 * Q * Bv * Cbox) *
        (shellJ B c : ℝ) * L ^ 2 * B ^ d := by
  unfold derivRowPhaseBound derivRowA3 derivRowA2
  have hB0 : 0 ≤ B := hB.le
  have hL0 : 0 ≤ L := hB0.trans hBL
  have hJ : 0 ≤ (shellJ B c : ℝ) := Nat.cast_nonneg _
  have hBd : 0 ≤ B ^ d := Real.rpow_nonneg hB0 d
  have hB1d : B ^ (1 + d) = B * B ^ d := by
    rw [Real.rpow_add hB, Real.rpow_one]
  have hnu_simp : ν⁻¹ * (3 * ν) ^ (3 : ℕ) = 27 * ν ^ 2 := by
    have h3 : (3 * ν) ^ (3 : ℕ) = 27 * ν ^ 3 := by ring
    rw [h3]
    calc ν⁻¹ * (27 * ν ^ 3) = 27 * (ν⁻¹ * ν) * ν ^ 2 := by ring
      _ = 27 * ν ^ 2 := by rw [inv_mul_cancel₀ hν.ne']; ring
  have h36 : (3 * ν) ^ (3 : ℕ) = 27 * ν ^ 3 := by ring
  have hfirst : P * (2 / 3) * (Cv * 16 * (shellJ B c : ℝ) * B ^ d) * L ^ 2 =
      (32 / 3) * P * Cv * (shellJ B c : ℝ) * B ^ d * L ^ 2 := by ring
  have hsecond : Q * Bv * ν⁻¹ *
        (Cbox * (3 * ν) ^ (3 : ℕ) * 16 * (shellJ B c : ℝ) * B ^ (1 + d)) * L =
      432 * Q * Bv * Cbox * (shellJ B c : ℝ) * (ν ^ 2 * B) * B ^ d * L := by
    rw [h36, hB1d]
    field_simp [hν.ne']
    ring
  rw [hfirst, hsecond]
  have hcoef : 0 ≤ 432 * Q * Bv * Cbox * (shellJ B c : ℝ) := by positivity
  have hnuB : ν ^ 2 * B ≤ L := by
    have hnu2 : ν ^ 2 ≤ 1 := by nlinarith [hν.le, hν1]
    have : ν ^ 2 * B ≤ 1 * B := mul_le_mul_of_nonneg_right hnu2 hB0
    nlinarith [hBL, hB0]
  have hterm : 432 * Q * Bv * Cbox * (shellJ B c : ℝ) * (ν ^ 2 * B) * B ^ d * L ≤
      432 * Q * Bv * Cbox * (shellJ B c : ℝ) * L * B ^ d * L := by
    gcongr
  have hrhs_eq : ((32 / 3) * P * Cv + 432 * Q * Bv * Cbox) *
      (shellJ B c : ℝ) * L ^ 2 * B ^ d =
      (32 / 3) * P * Cv * (shellJ B c : ℝ) * B ^ d * L ^ 2 +
        432 * Q * Bv * Cbox * (shellJ B c : ℝ) * L * B ^ d * L := by
    ring
  rw [hrhs_eq]
  linarith

/-- Explicit-scale `RowL1BoundCLM` for `∂_v A`, with both genuine integrability
and the `L² B^d` shell bound. -/
theorem RowL1BoundCLM_partialVA_of_scales {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hα : 0 < α) (hbase : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f Φ) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {B c ν d L Bv : ℝ} (hB : 0 < B) (hc : 0 < c) (hν : 0 < ν) (hcB : c ≤ B)
    (hBL : B ≤ L) (hL1 : L ≤ 1) (hν1 : ν ≤ 1)
    (hd0 : 0 ≤ d) (hdhalf : d < 1 / 2) (hdα : α ≤ 2 - d)
    (h2B : 2 * B ≤ 1 / 2)
    {Cχ : ℝ} (hCχ0 : 0 ≤ Cχ) (hCχ : ∀ r : ℝ, 0 < r → |deriv χ r| ≤ Cχ)
    (hBv0 : 0 ≤ Bv)
    {Cv Cbox : ℝ} (hCv : 0 ≤ Cv) (hCbox : 0 ≤ Cbox)
    {s : ℝ} (hs : s ∈ Set.Icc 0 T)
    (hposlip : ∀ u ∈ Set.Ioc (0 : ℝ) L, ∀ (x v₁ v₂ : Pos),
      ‖position (Φ (s + u) s (x, v₁)) - position (Φ (s + u) s (x, v₂))‖ ≤
        2 * u * ‖v₁ - v₂‖)
    (hvellip : ∀ u ∈ Set.Ioc (0 : ℝ) L, ∀ (x v₁ v₂ : Pos),
      ‖velocity (Φ (s + u) s (x, v₁)) - velocity (Φ (s + u) s (x, v₂))‖ ≤
        Bv * ‖v₁ - v₂‖)
    (hvisit3 : ∀ r ∈ profileTimeInterval T, ∀ a : ℝ, 0 < a → ∀ p : Phase,
      (vlasovMeasure f s).real {x : Phase | ‖relPos Φ r s x p‖ ≤ a} ≤ Cv * a ^ 3)
    (hvisitbox : ∀ r ∈ profileTimeInterval T, ∀ a b : ℝ, 0 < a → 0 < b →
      ∀ p : Phase,
        (vlasovMeasure f s).real {x : Phase |
          ‖relPos Φ r s x p‖ ≤ a ∧ ‖relVel Φ r s x p‖ ≤ b} ≤
            Cbox * a ^ 3 * b ^ 3) :
    RowL1BoundCLM (vlasovMeasure f s)
      (partialVA α f χ B c ν L s Φ)
      (((32 / 3) * derivP α Cχ * Cv + 432 * derivQ Cχ * Bv * Cbox) *
        (shellJ B c : ℝ) * L ^ 2 * B ^ d) := by
  have hL0 : 0 < L := lt_of_lt_of_le hB hBL
  let P : ℝ := derivP α Cχ
  let Q : ℝ := derivQ Cχ
  have hP0 : 0 ≤ P := by unfold P derivP; positivity
  have hQ0 : 0 ≤ Q := by unfold Q derivQ; positivity
  have hBound := derivRowPhaseBound_le_shell (P := P) (Q := Q)
    (B := B) (c := c) (d := d) (ν := ν) (L := L) (Cv := Cv) (Cbox := Cbox)
    (Bv := Bv) hP0 hQ0 hB hν hν1 hCv hCbox hBv0 hBL
  have hRowInt : ∀ z : Phase,
      ∫ w : Phase, ‖partialVA α f χ B c ν L s Φ z w‖ ∂(vlasovMeasure f s) ≤
        derivRowPhaseBound P Q B c d ν L Cv Cbox Bv := by
    intro z
    exact norm_partialVA_row_integral_le (f := f) (Φ := Φ) hbase hframe hχ
      hB hc hν hcB hα hd0 hdhalf hdα h2B hCχ0 hCχ hBv0 hCv hCbox
      hs hL0 hL1 hposlip hvellip hvisit3 hvisitbox z
  have hColInt : ∀ p : Phase,
      ∫ z : Phase, ‖partialVA α f χ B c ν L s Φ z p‖ ∂(vlasovMeasure f s) ≤
        derivRowPhaseBound P Q B c d ν L Cv Cbox Bv := by
    intro p
    exact norm_partialVA_col_integral_le (f := f) (Φ := Φ) hbase hframe hχ
      hB hc hν hcB hα hd0 hdhalf hdα h2B hCχ0 hCχ hBv0 hCv hCbox
      hs hL0 hL1 hposlip hvellip hvisit3 hvisitbox p
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w
    exact (integrable_partialVA_row_col (f := f) (Φ := Φ) hbase hframe hχ
      hB hc hν hcB hα hd0 hdhalf hdα h2B hCχ0 hCχ hBv0 hCv hCbox
      hs hL0 hL1 hposlip hvellip hvisit3 hvisitbox w w).1
  · intro w'
    exact (integrable_partialVA_row_col (f := f) (Φ := Φ) hbase hframe hχ
      hB hc hν hcB hα hd0 hdhalf hdα h2B hCχ0 hCχ hBv0 hCv hCbox
      hs hL0 hL1 hposlip hvellip hvisit3 hvisitbox w' w').2
  · intro w
    exact (hRowInt w).trans hBound
  · intro w'
    exact (hColInt w').trans hBound

/-- Eventual uniform smallness of `L` for a compact shell family. -/
lemma shellMidScaleData_eventually_L_le_deriv {K : Set ℝ} {sc : ℝ → MidScales}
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

/-- Eventual `2B ≤ 1/2` for a compact shell family. -/
lemma shellMidScaleData_eventually_B_quarter {K : Set ℝ} {sc : ℝ → MidScales}
    (scData : ShellMidScaleData K sc) :
    ∀ᶠ N : ℕ in atTop, ∀ z ∈ K, 2 * (sc z).B N ≤ 1 / 2 := by
  obtain ⟨CBL, hCBL0, hCBL⟩ := scData.B_little_L
  have hsmall : ∀ᶠ N : ℕ in atTop,
      (CBL + 1) * (N : ℝ) ^ (-scData.delta) ≤ 1 / 4 :=
    eventually_mul_rpow_neg_le scData.delta_pos (by positivity) (by norm_num)
  filter_upwards [shellMidScaleData_eventually_basic scData, hCBL, hsmall,
    eventually_ge_atTop 1] with N hbasic hBLN hsm hN1
  intro z hz
  obtain ⟨hBpos, hcpos, hLpos, hnupos, hcB, hBL, hL1, hnu1, h2B⟩ := hbasic z hz
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hNpow0 : 0 ≤ (N : ℝ) ^ (-scData.delta) := Real.rpow_nonneg hNpos.le _
  have hBle : (sc z).B N ≤ (CBL + 1) * (N : ℝ) ^ (-scData.delta) := by
    calc (sc z).B N ≤ CBL * (N : ℝ) ^ (-scData.delta) * (sc z).L N := hBLN z hz
      _ ≤ (CBL + 1) * (N : ℝ) ^ (-scData.delta) * (sc z).L N := by
          refine mul_le_mul_of_nonneg_right ?_ hLpos.le
          exact mul_le_mul_of_nonneg_right (by linarith) hNpow0
      _ ≤ (CBL + 1) * (N : ℝ) ^ (-scData.delta) * 1 := by gcongr
      _ = (CBL + 1) * (N : ℝ) ^ (-scData.delta) := mul_one _
  have hle1 : (sc z).B N ≤ 1 / 4 := hBle.trans hsm
  linarith

/-- Uniform `N^η`-loss row and column `L¹` bound for `∂_v A` over a compact
shell family, with the exact scale `L² B^d`. -/
theorem n2_deriv_row_L1 {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hα : 0 < α) (hbase : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f Φ)
    {K : Set ℝ} {sc : ℝ → MidScales} (scData : ShellMidScaleData K sc)
    (hd : ∀ z ∈ K, (sc z).d ≤ 2 - α)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ z ∈ K,
      ∀ s ∈ Set.Icc 0 T,
        RowL1BoundCLM (vlasovMeasure f s)
          (partialVA α f χ ((sc z).B N) ((sc z).c N) ((sc z).nu N) ((sc z).L N) s Φ)
          (C * (N : ℝ) ^ η * ((sc z).L N) ^ 2 * ((sc z).B N) ^ (sc z).d) := by
  intro η hη
  set η' : ℝ := η / 2 with hη'def
  have hη' : 0 < η' := by positivity
  obtain ⟨Cv, hCv0, hvisit_all⟩ := measure_laterBall_le (α := α) (T := T) hbase hframe
  obtain ⟨Cbox, hCbox0, hvisitbox_all⟩ := visit_phaseBox_le (f := f) (Φ := Φ) hbase hframe
  obtain ⟨Bv, hBv0, hvel_all⟩ := velocity_slice_lipschitz_shifted (f := f) (Φ := Φ) hbase hframe
  obtain ⟨LT, hLT0, hposTaylor⟩ := position_slice_lipschitz_shifted (f := f) (Φ := Φ) hbase hframe
  obtain ⟨Cχ, hCχ0, hCχ⟩ := smoothCutoff_exists_deriv_bound hχ
  obtain ⟨Cj, hCj0, hJ⟩ := shellMidScaleData_eventually_shellJ_le scData hη'
  let C0 : ℝ := (32 / 3) * derivP α Cχ * Cv + 432 * derivQ Cχ * Bv * Cbox
  have hC00 : 0 ≤ C0 := by
    dsimp only [C0]
    have hP0 : 0 ≤ derivP α Cχ := by unfold derivP; positivity
    have hQ0 : 0 ≤ derivQ Cχ := by unfold derivQ; positivity
    have h1 : 0 ≤ (32 / 3) * derivP α Cχ * Cv := by positivity
    have h2 : 0 ≤ 432 * derivQ Cχ * Bv * Cbox := by positivity
    linarith
  let C : ℝ := max 1 (C0 * Cj)
  have hC0 : 0 ≤ C := le_trans zero_le_one (le_max_left _ _)
  refine ⟨C, hC0, ?_⟩
  let ε : ℝ := 1 / (LT + 1)
  have hε : 0 < ε := by dsimp only [ε]; positivity
  filter_upwards [shellMidScaleData_eventually_basic scData,
    shellMidScaleData_eventually_B_quarter scData,
    shellMidScaleData_eventually_L_le_deriv scData hε, hJ, eventually_ge_atTop 1]
    with N hbasic hBquarter hLεN hJN hN1
  intro z hz s hs
  obtain ⟨hBpos, hcpos, hLpos, hnupos, hcB, hBL, hL1, hnu1, h2B1⟩ := hbasic z hz
  have h2B : 2 * (sc z).B N ≤ 1 / 2 := hBquarter z hz
  have hd0 : 0 ≤ (sc z).d := scData.d_nonneg z hz
  have hdhalf : (sc z).d < 1 / 2 := scData.d_lt_half z hz
  have hdα : α ≤ 2 - (sc z).d := by linarith [hd z hz]
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hprof : ∀ u ∈ Set.Ioc (0 : ℝ) ((sc z).L N), s + u ∈ profileTimeInterval T := by
    intro u hu
    exact ⟨by linarith [hs.1, hu.1.le], by linarith [hs.2, hu.2, hL1]⟩
  have hvisit3 : ∀ r ∈ profileTimeInterval T, ∀ a : ℝ, 0 < a → ∀ p : Phase,
      (vlasovMeasure f s).real {x : Phase | ‖relPos Φ r s x p‖ ≤ a} ≤ Cv * a ^ 3 :=
    fun r hr a ha p => hvisit_all s hsprof r hr a ha p
  have hvisitbox : ∀ r ∈ profileTimeInterval T, ∀ a b : ℝ, 0 < a → 0 < b →
      ∀ p : Phase,
        (vlasovMeasure f s).real {x : Phase |
          ‖relPos Φ r s x p‖ ≤ a ∧ ‖relVel Φ r s x p‖ ≤ b} ≤
            Cbox * a ^ 3 * b ^ 3 :=
    fun r hr a b ha hb p => hvisitbox_all s hsprof r hr a ha b hb p
  have hposlip : ∀ u ∈ Set.Ioc (0 : ℝ) ((sc z).L N), ∀ (x v₁ v₂ : Pos),
      ‖position (Φ (s + u) s (x, v₁)) - position (Φ (s + u) s (x, v₂))‖ ≤
        2 * u * ‖v₁ - v₂‖ := by
    intro u hu x v₁ v₂
    have hu0 : 0 ≤ u := hu.1.le
    have hu_le_L : u ≤ (sc z).L N := hu.2
    have hu_le1 : u ≤ 1 := hu_le_L.trans hL1
    have hmem : s + u ∈ profileTimeInterval T := hprof u hu
    have hsmall : LT * u ^ 2 ≤ 1 := by
      have hu_le_ε : u ≤ ε := hu_le_L.trans (hLεN z hz)
      have hu2 : u ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ hu0 hu_le_ε 2
      have h1 : LT * u ^ 2 ≤ LT * ε ^ 2 := mul_le_mul_of_nonneg_left hu2 hLT0
      have hεerg : LT * ε ^ 2 ≤ 1 := by
        have hEq : LT * ε ^ 2 = LT / (LT + 1) ^ 2 := by
          dsimp only [ε]
          rw [div_pow, one_pow]
          field_simp
        rw [hEq, div_le_one (by positivity)]
        nlinarith [hLT0]
      linarith
    exact hposTaylor s hs u ⟨hu0, hu_le1⟩ x v₁ v₂ hmem hsmall
  have hvellip : ∀ u ∈ Set.Ioc (0 : ℝ) ((sc z).L N), ∀ (x v₁ v₂ : Pos),
      ‖velocity (Φ (s + u) s (x, v₁)) - velocity (Φ (s + u) s (x, v₂))‖ ≤
        Bv * ‖v₁ - v₂‖ := by
    intro u hu x v₁ v₂
    exact hvel_all (s + u) (hprof u hu) s hs x v₁ v₂
  have hres := RowL1BoundCLM_partialVA_of_scales (f := f) (Φ := Φ)
    (B := (sc z).B N) (c := (sc z).c N) (ν := (sc z).nu N)
    (d := (sc z).d) (L := (sc z).L N) (Bv := Bv)
    hα hbase hframe hχ hBpos hcpos hnupos hcB hBL hL1 hnu1
    hd0 hdhalf hdα h2B hCχ0 hCχ hBv0 hCv0 hCbox0 hs hposlip hvellip hvisit3 hvisitbox
  have hmul : C0 * (shellJ ((sc z).B N) ((sc z).c N) : ℝ) ≤ C * (N : ℝ) ^ η := by
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    have hNη'0 : 0 ≤ (N : ℝ) ^ η' := Real.rpow_nonneg hNpos.le η'
    have hNη'le : (N : ℝ) ^ η' ≤ (N : ℝ) ^ η :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by linarith [hη])
    have hJle : (shellJ ((sc z).B N) ((sc z).c N) : ℝ) ≤ Cj * (N : ℝ) ^ η' := by
      simpa using hJN z hz
    have hCjle : C0 * Cj ≤ C := by
      dsimp only [C]
      exact le_max_right 1 (C0 * Cj)
    calc C0 * (shellJ ((sc z).B N) ((sc z).c N) : ℝ)
        ≤ C0 * (Cj * (N : ℝ) ^ η') := mul_le_mul_of_nonneg_left hJle hC00
      _ = (C0 * Cj) * (N : ℝ) ^ η' := by ring
      _ ≤ C * (N : ℝ) ^ η' := mul_le_mul_of_nonneg_right hCjle hNη'0
      _ ≤ C * (N : ℝ) ^ η := mul_le_mul_of_nonneg_left hNη'le hC0
  have hle : (((32 / 3) * derivP α Cχ * Cv + 432 * derivQ Cχ * Bv * Cbox) *
        (shellJ ((sc z).B N) ((sc z).c N) : ℝ) * ((sc z).L N) ^ 2 *
          ((sc z).B N) ^ (sc z).d) ≤
      C * (N : ℝ) ^ η * ((sc z).L N) ^ 2 * ((sc z).B N) ^ (sc z).d := by
    have hL20 : 0 ≤ ((sc z).L N) ^ 2 := sq_nonneg _
    have hBd0 : 0 ≤ ((sc z).B N) ^ (sc z).d := Real.rpow_nonneg hBpos.le _
    have hmul' : ((32 / 3) * derivP α Cχ * Cv + 432 * derivQ Cχ * Bv * Cbox) *
        (shellJ ((sc z).B N) ((sc z).c N) : ℝ) ≤ C * (N : ℝ) ^ η := by
      simpa [C0] using hmul
    calc (((32 / 3) * derivP α Cχ * Cv + 432 * derivQ Cχ * Bv * Cbox) *
          (shellJ ((sc z).B N) ((sc z).c N) : ℝ) * ((sc z).L N) ^ 2) *
          ((sc z).B N) ^ (sc z).d
        = (((32 / 3) * derivP α Cχ * Cv + 432 * derivQ Cχ * Bv * Cbox) *
            (shellJ ((sc z).B N) ((sc z).c N) : ℝ)) *
            (((sc z).L N) ^ 2 * ((sc z).B N) ^ (sc z).d) := by ring
      _ ≤ (C * (N : ℝ) ^ η) *
            (((sc z).L N) ^ 2 * ((sc z).B N) ^ (sc z).d) :=
          mul_le_mul_of_nonneg_right hmul' (mul_nonneg hL20 hBd0)
      _ = C * (N : ℝ) ^ η * ((sc z).L N) ^ 2 * ((sc z).B N) ^ (sc z).d := by ring
  exact RowL1BoundCLM.mono hres hle

end RieszChaos.N2
