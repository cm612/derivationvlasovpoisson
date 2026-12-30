module

public import RieszChaos.ProofsB.N2Force.N2ForceAbsorb
public import RieszChaos.ProofsB.N2Force.N2ForceVisitUniform
public import RieszChaos.ProofsB.N2Force.N2ForceALU
public import RieszChaos.ProofsB.N2Force.N2ForceDerivRow
public import RieszChaos.ProofsB.N2Force.N2ForceDerivCol

/-!
# N2: the two force-weighted estimates

The uniform force-weighted bounds
`E_k |K_ik| (|A| + L|U|) ≲_* B^{2d}`,
`E_k |K_ik| |∂_v A| ≲_* B^d + ν^{-1} B^{2d}`
and their `E_i` analogues, uniformly over a compact shell family and with
arbitrary `N^η` losses.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace ENNReal BigOperators Interval

namespace RieszChaos.N2

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

theorem n2_force_L1 {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα1 : 1 < α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {K : Set ℝ} {sc : ℝ → MidScales} (scData : ShellMidScaleData K sc)
    (hd : ∀ z ∈ K, (sc z).d ≤ 2 - α)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ z ∈ K,
      ∀ s ∈ Set.Icc (0 : ℝ) T,
        ForceWeightedL1Bound α (vlasovMeasure f s)
            (n2A α f χ ((sc z).B N) ((sc z).c N) ((sc z).nu N) ((sc z).L N) s Φ)
            (C * (N : ℝ) ^ η * ((sc z).B N) ^ (2 * (sc z).d)) ∧
          ForceWeightedL1Bound α (vlasovMeasure f s)
            (n2LU α f χ ((sc z).B N) ((sc z).c N) ((sc z).nu N) ((sc z).L N) s Φ)
            (C * (N : ℝ) ^ η * ((sc z).B N) ^ (2 * (sc z).d)) ∧
            ForceWeightedL1Bound α (vlasovMeasure f s)
              (partialVA α f χ ((sc z).B N) ((sc z).c N) ((sc z).nu N) ((sc z).L N) s Φ)
              (C * (N : ℝ) ^ η * (((sc z).B N) ^ (sc z).d +
                ((sc z).nu N)⁻¹ * ((sc z).B N) ^ (2 * (sc z).d))) := by
  intro η hη
  by_cases hKne : K.Nonempty
  · obtain ⟨z0, hz0⟩ := hKne
    have hα2 : α ≤ 2 := by
      have hdz := hd z0 hz0
      have hd0z := scData.d_nonneg z0 hz0
      linarith
    have hα0 : 0 < α := by linarith
    have hα3 : α < 3 := by linarith
    obtain ⟨Cv3, hCv30, hvisit3_all⟩ := measure_laterBall_le (α := α) (T := T) hbase hframe
    obtain ⟨Cbox, hCbox0, hvisitbox_all⟩ := visit_phaseBox_le (f := f) (Φ := Φ) hbase hframe
    obtain ⟨Bv, hBv0, hvel_all⟩ := velocity_slice_lipschitz_shifted (f := f) (Φ := Φ) hbase hframe
    obtain ⟨LT, hLT0, hpos_all⟩ := position_slice_lipschitz_shifted (f := f) (Φ := Φ) hbase hframe
    obtain ⟨Cχ, hCχ0, hCχ⟩ := smoothCutoff_exists_deriv_bound hχ
    obtain ⟨Cconv, hCconv0, hconv_all⟩ := force_weight_conv_le (α := α) (T := T)
      (f := f) (Φ := Φ) hα0 hα3 hbase hframe
    obtain ⟨h₁, hh₁pos, Cv, hCv0, hvisit_uniform⟩ :=
      weighted_visit_le_uniform hα1 hα2 hbase hframe
    have hepos : 0 < η / 2 := by positivity
    obtain ⟨Cj0, hCj00, hJ_all⟩ := shellMidScaleData_eventually_shellJ_le scData hepos
    obtain ⟨Cjl, hCjl0, hJl_all⟩ := eventually_shellJ_mul_log_le scData hepos
    let P : ℝ := derivP α Cχ
    let Q : ℝ := derivQ Cχ
    have hP0 : 0 ≤ P := by unfold P derivP; positivity
    have hQ0 : 0 ≤ Q := by unfold Q derivQ; positivity
    let Cj : ℝ := max 1 Cj0
    have hCj0_nonneg : 0 ≤ Cj := le_trans zero_le_one (le_max_left _ _)
    have hCj0_le : Cj0 ≤ Cj := le_max_right _ _
    let C : ℝ := 1 + 64 * (1 + Cv + Cv3 * Cconv) * Cj +
      128 * P * Cv * Cjl +
      64 * P * Cv3 * Cconv * Cj +
      32 * Q * Bv * Cv * Cj +
      1024 * Q * Bv * Cbox * Cconv * Cj
    have hC0 : 0 ≤ C := by
      dsimp only [C]
      have hAcoef : 0 ≤ 64 * (1 + Cv + Cv3 * Cconv) * Cj := by positivity
      have hBcoef : 0 ≤ 128 * P * Cv * Cjl := by positivity
      have hCcoef : 0 ≤ 64 * P * Cv3 * Cconv * Cj := by positivity
      have hDcoef : 0 ≤ 32 * Q * Bv * Cv * Cj := by positivity
      have hEcoef : 0 ≤ 1024 * Q * Bv * Cbox * Cconv * Cj := by positivity
      linarith
    refine ⟨C, hC0, ?_⟩
    let ε : ℝ := min h₁ (min (1 / (LT + 1)) 1)
    have hεpos : 0 < ε := by
      refine lt_min hh₁pos (lt_min ?_ zero_lt_one)
      positivity
    filter_upwards [shellMidScaleData_eventually_basic scData,
      shellMidScaleData_eventually_B_quarter scData,
      shellMidScaleData_eventually_twoB_le_L scData,
      shellMidScaleData_eventually_L_le_deriv scData hεpos,
      hJ_all, hJl_all, eventually_ge_atTop 1]
      with N hbasicN hBquarter h2BLN hLεN hJN hJlN hN1
    intro z hz s hs
    obtain ⟨hBpos, hcpos, hLpos, hnupos, hcB, hBL, hL1, hnu1, h2B1⟩ := hbasicN z hz
    have hBquarter_z : 2 * (sc z).B N ≤ 1 / 2 := hBquarter z hz
    have h2BL : 2 * (sc z).B N ≤ (sc z).L N := h2BLN z hz
    have hLε : (sc z).L N ≤ ε := hLεN z hz
    have hLh₁ : (sc z).L N ≤ h₁ := le_trans hLε (min_le_left _ _)
    have hLsmall : (sc z).L N ≤ 1 / (LT + 1) := by
      refine le_trans hLε ?_
      exact le_trans (min_le_right _ _) (min_le_left _ _)
    have hL0 : 0 < (sc z).L N := hLpos
    have hd0 : 0 ≤ (sc z).d := scData.d_nonneg z hz
    have hdhalf : (sc z).d < 1 / 2 := scData.d_lt_half z hz
    have hdα : (sc z).d ≤ 2 - α := hd z hz
    have hsI : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
    have hvisit : WeightedVisitBound α T (sc z).d f Φ h₁ Cv :=
      hvisit_uniform (sc z).d hd0 hdα hdhalf
    have hvisit3 : ∀ r ∈ profileTimeInterval T, ∀ a : ℝ, 0 < a → ∀ z' : Phase,
        (vlasovMeasure f s).real {z : Phase |
          ‖position (Φ r s z) - position (Φ r s z')‖ ≤ a} ≤ Cv3 * a ^ 3 :=
      fun r hr a ha z' => hvisit3_all s hsI r hr a ha z'
    have hvisitbox : ∀ r ∈ profileTimeInterval T, ∀ a b : ℝ, 0 < a → 0 < b →
        ∀ p : Phase,
          (vlasovMeasure f s).real {x : Phase |
            ‖relPos Φ r s x p‖ ≤ a ∧ ‖relVel Φ r s x p‖ ≤ b} ≤
              Cbox * a ^ 3 * b ^ 3 :=
      fun r hr a b ha hb p => hvisitbox_all s hsI r hr a ha b hb p
    have hWint_of : ∀ p : Phase,
        Integrable (fun x : Phase => forceWeight α p x) (vlasovMeasure f s) := by
      intro p
      have h := (hconv_all s hsI (position p)).1
      simpa [forceWeight] using h
    have hWconv_of : ∀ p : Phase,
        (∫ x : Phase, forceWeight α p x ∂(vlasovMeasure f s)) ≤ Cconv := by
      intro p
      have h := (hconv_all s hsI (position p)).2
      simpa [forceWeight] using h
    have hposlip : ∀ u ∈ Set.Ioc (0 : ℝ) ((sc z).L N), ∀ (x v₁ v₂ : Pos),
        ‖position (Φ (s + u) s (x, v₁)) - position (Φ (s + u) s (x, v₂))‖ ≤
          2 * u * ‖v₁ - v₂‖ := by
      intro u hu x v₁ v₂
      have huIcc : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1.le, le_trans hu.2 hL1⟩
      have hrI : s + u ∈ profileTimeInterval T := by
        refine ⟨by linarith [hs.1, hu.1.le], ?_⟩
        linarith [hs.2, hu.2, hL1]
      have hu_le : u ≤ 1 / (LT + 1) := le_trans hu.2 hLsmall
      have hu_sq : u ^ 2 ≤ (1 / (LT + 1)) ^ 2 :=
        pow_le_pow_left₀ hu.1.le hu_le 2
      have hsmall : LT * u ^ 2 ≤ 1 := by
        have h1 : LT * u ^ 2 ≤ LT * (1 / (LT + 1)) ^ 2 :=
          mul_le_mul_of_nonneg_left hu_sq hLT0
        have h2 : LT * (1 / (LT + 1)) ^ 2 ≤ 1 := by
          have hLT1 : 0 < LT + 1 := by linarith
          have hpos_sq : 0 < (LT + 1) ^ 2 := by positivity
          have hcalc : LT * (1 / (LT + 1)) ^ 2 = LT / (LT + 1) ^ 2 := by field_simp
          rw [hcalc, div_le_one (by positivity)]
          nlinarith [sq_nonneg LT, hLT0]
        linarith
      exact hpos_all s hs u huIcc x v₁ v₂ hrI hsmall
    have hvellip : ∀ u ∈ Set.Ioc (0 : ℝ) ((sc z).L N), ∀ (x v₁ v₂ : Pos),
        ‖velocity (Φ (s + u) s (x, v₁)) - velocity (Φ (s + u) s (x, v₂))‖ ≤
          Bv * ‖v₁ - v₂‖ := by
      intro u hu x v₁ v₂
      have hrI : s + u ∈ profileTimeInterval T := by
        refine ⟨by linarith [hs.1, hu.1.le], ?_⟩
        linarith [hs.2, hu.2, hL1]
      exact hvel_all (s + u) hrI s hs x v₁ v₂
    -- fixed-scale constants and eventual absorption
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hNη2 : 0 ≤ (N : ℝ) ^ (η / 2) := Real.rpow_nonneg hNpos.le _
    have hNη : 0 ≤ (N : ℝ) ^ η := Real.rpow_nonneg hNpos.le _
    have hNη2_le : (N : ℝ) ^ (η / 2) ≤ (N : ℝ) ^ η :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by linarith)
    have hBpow1d : 0 ≤ (sc z).B N ^ (1 + (sc z).d) := Real.rpow_nonneg hBpos.le _
    have hBpowd : 0 ≤ (sc z).B N ^ (sc z).d := Real.rpow_nonneg hBpos.le _
    have hBpow2d : 0 ≤ (sc z).B N ^ (2 * (sc z).d) := Real.rpow_nonneg hBpos.le _
    have hnuinv0 : 0 ≤ ((sc z).nu N)⁻¹ := inv_nonneg.mpr hnupos.le
    have hJz_le : (shellJ ((sc z).B N) ((sc z).c N) : ℝ) ≤ Cj * (N : ℝ) ^ (η / 2) := by
      have h := hJN z hz
      have hCjle : Cj0 ≤ Cj := hCj0_le
      calc (shellJ ((sc z).B N) ((sc z).c N) : ℝ) ≤ Cj0 * (N : ℝ) ^ (η / 2) := h
        _ ≤ Cj * (N : ℝ) ^ (η / 2) := mul_le_mul_of_nonneg_right hCjle hNη2
    have hJz_le_eta : (shellJ ((sc z).B N) ((sc z).c N) : ℝ) ≤ Cj * (N : ℝ) ^ η := by
      calc (shellJ ((sc z).B N) ((sc z).c N) : ℝ) ≤ Cj * (N : ℝ) ^ (η / 2) := hJz_le
        _ ≤ Cj * (N : ℝ) ^ η := mul_le_mul_of_nonneg_left hNη2_le hCj0_nonneg
    have hCA_bound : forceScaleA ((sc z).B N) ((sc z).c N) (sc z).d Cv Cv3 Cconv ≤
        C * (N : ℝ) ^ η * ((sc z).B N) ^ (2 * (sc z).d) := by
      unfold forceScaleA
      have hstep : 64 * (shellJ ((sc z).B N) ((sc z).c N) : ℝ) *
            (1 + Cv + Cv3 * Cconv) * (sc z).B N ^ (2 * (sc z).d) ≤
          64 * (Cj * (N : ℝ) ^ (η / 2)) * (1 + Cv + Cv3 * Cconv) *
            (sc z).B N ^ (2 * (sc z).d) := by
        have hA0 : 0 ≤ 1 + Cv + Cv3 * Cconv := by positivity
        have hJmid : (shellJ ((sc z).B N) ((sc z).c N) : ℝ) *
            (1 + Cv + Cv3 * Cconv) * (sc z).B N ^ (2 * (sc z).d) ≤
            (Cj * (N : ℝ) ^ (η / 2)) *
              (1 + Cv + Cv3 * Cconv) * (sc z).B N ^ (2 * (sc z).d) := by
          refine mul_le_mul_of_nonneg_right ?_ hBpow2d
          exact mul_le_mul_of_nonneg_right hJz_le hA0
        calc 64 * (shellJ ((sc z).B N) ((sc z).c N) : ℝ) *
              (1 + Cv + Cv3 * Cconv) * (sc z).B N ^ (2 * (sc z).d)
            = 64 * ((shellJ ((sc z).B N) ((sc z).c N) : ℝ) *
                (1 + Cv + Cv3 * Cconv) * (sc z).B N ^ (2 * (sc z).d)) := by ring
          _ ≤ 64 * ((Cj * (N : ℝ) ^ (η / 2)) *
                (1 + Cv + Cv3 * Cconv) * (sc z).B N ^ (2 * (sc z).d)) :=
              mul_le_mul_of_nonneg_left hJmid (by norm_num)
          _ = 64 * (Cj * (N : ℝ) ^ (η / 2)) * (1 + Cv + Cv3 * Cconv) *
                (sc z).B N ^ (2 * (sc z).d) := by ring
      refine hstep.trans ?_
      have hcoef : 0 ≤ 64 * (1 + Cv + Cv3 * Cconv) * Cj := by positivity
      have hNeta : (N : ℝ) ^ (η / 2) * (N : ℝ) ^ (η / 2) ≤ (N : ℝ) ^ η := by
        rw [← Real.rpow_add hNpos]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by linarith)
      calc 64 * (Cj * (N : ℝ) ^ (η / 2)) * (1 + Cv + Cv3 * Cconv) *
            (sc z).B N ^ (2 * (sc z).d)
          = (64 * (1 + Cv + Cv3 * Cconv) * Cj) * (N : ℝ) ^ (η / 2) *
              (sc z).B N ^ (2 * (sc z).d) := by ring
        _ ≤ (64 * (1 + Cv + Cv3 * Cconv) * Cj) * (N : ℝ) ^ η *
              (sc z).B N ^ (2 * (sc z).d) := by
            have h1 : (N : ℝ) ^ (η / 2) * (sc z).B N ^ (2 * (sc z).d) ≤
                (N : ℝ) ^ η * (sc z).B N ^ (2 * (sc z).d) :=
              mul_le_mul_of_nonneg_right hNη2_le hBpow2d
            nlinarith [hBpow2d, hcoef]
        _ ≤ C * (N : ℝ) ^ η * (sc z).B N ^ (2 * (sc z).d) := by
            have hCle : 64 * (1 + Cv + Cv3 * Cconv) * Cj ≤ C := by
              dsimp only [C]
              have h2 : 0 ≤ 128 * P * Cv * Cjl := by positivity
              have h3 : 0 ≤ 64 * P * Cv3 * Cconv * Cj := by positivity
              have h4 : 0 ≤ 32 * Q * Bv * Cv * Cj := by positivity
              have h5 : 0 ≤ 1024 * Q * Bv * Cbox * Cconv * Cj := by positivity
              linarith
            calc (64 * (1 + Cv + Cv3 * Cconv) * Cj) * (N : ℝ) ^ η *
                  (sc z).B N ^ (2 * (sc z).d)
                = (64 * (1 + Cv + Cv3 * Cconv) * Cj) *
                    ((N : ℝ) ^ η * (sc z).B N ^ (2 * (sc z).d)) := by ring
              _ ≤ C * ((N : ℝ) ^ η * (sc z).B N ^ (2 * (sc z).d)) :=
                  mul_le_mul_of_nonneg_right hCle (mul_nonneg hNη hBpow2d)
              _ = C * (N : ℝ) ^ η * (sc z).B N ^ (2 * (sc z).d) := by ring
    have hCD_bound : forceScaleD ((sc z).B N) ((sc z).c N) ((sc z).nu N) (sc z).d
          Cv Cv3 Cconv Bv Cbox P Q ≤
        C * (N : ℝ) ^ η * (((sc z).B N) ^ (sc z).d +
          ((sc z).nu N)⁻¹ * ((sc z).B N) ^ (2 * (sc z).d)) := by
      unfold forceScaleD
      have hJlz : (shellJ ((sc z).B N) ((sc z).c N) : ℝ) *
          (1 + Real.log (1 / (sc z).c N)) ≤ Cjl * (N : ℝ) ^ (η / 2) := hJlN z hz
      have hJz2 := hJz_le
      have hT1 : 128 * P * Cv *
            ((shellJ ((sc z).B N) ((sc z).c N) : ℝ) *
              (1 + Real.log (1 / (sc z).c N))) * (sc z).B N ^ (sc z).d ≤
          128 * P * Cv * Cjl * (N : ℝ) ^ η * (sc z).B N ^ (sc z).d := by
        have hc0 : 0 ≤ 128 * P * Cv := by positivity
        have h1 : 128 * P * Cv *
              ((shellJ ((sc z).B N) ((sc z).c N) : ℝ) *
                (1 + Real.log (1 / (sc z).c N))) ≤ 128 * P * Cv *
                  (Cjl * (N : ℝ) ^ (η / 2)) := mul_le_mul_of_nonneg_left hJlz hc0
        calc 128 * P * Cv *
              ((shellJ ((sc z).B N) ((sc z).c N) : ℝ) *
                (1 + Real.log (1 / (sc z).c N))) * (sc z).B N ^ (sc z).d
            ≤ (128 * P * Cv * Cjl * (N : ℝ) ^ (η / 2)) * (sc z).B N ^ (sc z).d := by
              simpa [mul_assoc] using mul_le_mul_of_nonneg_right h1 hBpowd
          _ ≤ (128 * P * Cv * Cjl * (N : ℝ) ^ η) * (sc z).B N ^ (sc z).d := by
              have hcoef2 : 0 ≤ 128 * P * Cv * Cjl := by positivity
              refine mul_le_mul_of_nonneg_right ?_ hBpowd
              exact mul_le_mul_of_nonneg_left hNη2_le hcoef2
      have hT2 : 64 * P * Cv3 * Cconv *
            (shellJ ((sc z).B N) ((sc z).c N) : ℝ) * (sc z).B N ^ (sc z).d ≤
          64 * P * Cv3 * Cconv * Cj * (N : ℝ) ^ η * (sc z).B N ^ (sc z).d := by
        have hc0 : 0 ≤ 64 * P * Cv3 * Cconv := by positivity
        calc 64 * P * Cv3 * Cconv * (shellJ ((sc z).B N) ((sc z).c N) : ℝ) *
              (sc z).B N ^ (sc z).d
            ≤ (64 * P * Cv3 * Cconv * (Cj * (N : ℝ) ^ η)) * (sc z).B N ^ (sc z).d := by
              gcongr
          _ = 64 * P * Cv3 * Cconv * Cj * (N : ℝ) ^ η * (sc z).B N ^ (sc z).d := by ring
      have hT3 : 32 * Q * Bv * ((sc z).nu N)⁻¹ * Cv *
            (shellJ ((sc z).B N) ((sc z).c N) : ℝ) *
            (sc z).B N ^ (2 * (sc z).d) ≤
          32 * Q * Bv * Cv * Cj * (N : ℝ) ^ η *
            (((sc z).nu N)⁻¹ * (sc z).B N ^ (2 * (sc z).d)) := by
        have hc0 : 0 ≤ 32 * Q * Bv * Cv := by positivity
        have h1 : (shellJ ((sc z).B N) ((sc z).c N) : ℝ) * (sc z).B N ^ (2 * (sc z).d) ≤
            (Cj * (N : ℝ) ^ η) * (sc z).B N ^ (2 * (sc z).d) :=
          mul_le_mul_of_nonneg_right hJz_le_eta hBpow2d
        calc 32 * Q * Bv * ((sc z).nu N)⁻¹ * Cv *
              (shellJ ((sc z).B N) ((sc z).c N) : ℝ) *
              (sc z).B N ^ (2 * (sc z).d)
            = (32 * Q * Bv * Cv) * ((sc z).nu N)⁻¹ *
                ((shellJ ((sc z).B N) ((sc z).c N) : ℝ) * (sc z).B N ^ (2 * (sc z).d)) := by ring
          _ ≤ (32 * Q * Bv * Cv) * ((sc z).nu N)⁻¹ *
                ((Cj * (N : ℝ) ^ η) * (sc z).B N ^ (2 * (sc z).d)) := by
              refine mul_le_mul_of_nonneg_left h1 ?_
              positivity
          _ = 32 * Q * Bv * Cv * Cj * (N : ℝ) ^ η *
                (((sc z).nu N)⁻¹ * (sc z).B N ^ (2 * (sc z).d)) := by ring
      have hT4 : 1024 * Q * Bv * Cbox * Cconv * ((sc z).nu N)⁻¹ *
            (shellJ ((sc z).B N) ((sc z).c N) : ℝ) *
            (sc z).B N ^ (2 * (sc z).d) ≤
          1024 * Q * Bv * Cbox * Cconv * Cj * (N : ℝ) ^ η *
            (((sc z).nu N)⁻¹ * (sc z).B N ^ (2 * (sc z).d)) := by
        have h1 : (shellJ ((sc z).B N) ((sc z).c N) : ℝ) * (sc z).B N ^ (2 * (sc z).d) ≤
            (Cj * (N : ℝ) ^ η) * (sc z).B N ^ (2 * (sc z).d) :=
          mul_le_mul_of_nonneg_right hJz_le_eta hBpow2d
        calc 1024 * Q * Bv * Cbox * Cconv * ((sc z).nu N)⁻¹ *
              (shellJ ((sc z).B N) ((sc z).c N) : ℝ) *
              (sc z).B N ^ (2 * (sc z).d)
            = (1024 * Q * Bv * Cbox * Cconv) * ((sc z).nu N)⁻¹ *
                ((shellJ ((sc z).B N) ((sc z).c N) : ℝ) * (sc z).B N ^ (2 * (sc z).d)) := by ring
          _ ≤ (1024 * Q * Bv * Cbox * Cconv) * ((sc z).nu N)⁻¹ *
                ((Cj * (N : ℝ) ^ η) * (sc z).B N ^ (2 * (sc z).d)) := by
              refine mul_le_mul_of_nonneg_left h1 ?_
              positivity
          _ = 1024 * Q * Bv * Cbox * Cconv * Cj * (N : ℝ) ^ η *
                (((sc z).nu N)⁻¹ * (sc z).B N ^ (2 * (sc z).d)) := by ring
      have hsum :
          (shellJ ((sc z).B N) ((sc z).c N) : ℝ) *
            (128 * P * Cv * (1 + Real.log (1 / (sc z).c N)) *
                (sc z).B N ^ (sc z).d +
              64 * P * Cv3 * Cconv * (sc z).B N ^ (sc z).d +
              32 * Q * Bv * Cv * ((sc z).nu N)⁻¹ *
                (sc z).B N ^ (2 * (sc z).d) +
              1024 * Q * Bv * Cbox * Cconv * ((sc z).nu N)⁻¹ *
                (sc z).B N ^ (2 * (sc z).d)) =
          (128 * P * Cv * ((shellJ ((sc z).B N) ((sc z).c N) : ℝ) *
              (1 + Real.log (1 / (sc z).c N))) * (sc z).B N ^ (sc z).d +
            64 * P * Cv3 * Cconv * (shellJ ((sc z).B N) ((sc z).c N) : ℝ) *
              (sc z).B N ^ (sc z).d) +
            (32 * Q * Bv * ((sc z).nu N)⁻¹ * Cv *
              (shellJ ((sc z).B N) ((sc z).c N) : ℝ) *
                (sc z).B N ^ (2 * (sc z).d) +
              1024 * Q * Bv * Cbox * Cconv * ((sc z).nu N)⁻¹ *
                (shellJ ((sc z).B N) ((sc z).c N) : ℝ) *
                (sc z).B N ^ (2 * (sc z).d)) := by ring
      rw [hsum]
      have hadd := add_le_add (add_le_add hT1 hT2) (add_le_add hT3 hT4)
      refine hadd.trans ?_
      have hCle : 128 * P * Cv * Cjl + 64 * P * Cv3 * Cconv * Cj +
          32 * Q * Bv * Cv * Cj + 1024 * Q * Bv * Cbox * Cconv * Cj ≤ C := by
        dsimp only [C]
        have h0 : 0 ≤ 64 * (1 + Cv + Cv3 * Cconv) * Cj := by positivity
        linarith
      have hcoef0 : 0 ≤ 128 * P * Cv * Cjl + 64 * P * Cv3 * Cconv * Cj +
          32 * Q * Bv * Cv * Cj + 1024 * Q * Bv * Cbox * Cconv * Cj := by
        have h1 : 0 ≤ 128 * P * Cv * Cjl := by positivity
        have h2 : 0 ≤ 64 * P * Cv3 * Cconv * Cj := by positivity
        have h3 : 0 ≤ 32 * Q * Bv * Cv * Cj := by positivity
        have h4 : 0 ≤ 1024 * Q * Bv * Cbox * Cconv * Cj := by positivity
        linarith
      have hsum2 :
          (128 * P * Cv * Cjl * (N : ℝ) ^ η * (sc z).B N ^ (sc z).d +
            64 * P * Cv3 * Cconv * Cj * (N : ℝ) ^ η * (sc z).B N ^ (sc z).d) +
            (32 * Q * Bv * Cv * Cj * (N : ℝ) ^ η *
                (((sc z).nu N)⁻¹ * (sc z).B N ^ (2 * (sc z).d)) +
              1024 * Q * Bv * Cbox * Cconv * Cj * (N : ℝ) ^ η *
                (((sc z).nu N)⁻¹ * (sc z).B N ^ (2 * (sc z).d))) =
          (128 * P * Cv * Cjl + 64 * P * Cv3 * Cconv * Cj) * (N : ℝ) ^ η *
            (sc z).B N ^ (sc z).d +
          (32 * Q * Bv * Cv * Cj + 1024 * Q * Bv * Cbox * Cconv * Cj) *
            (N : ℝ) ^ η *
            (((sc z).nu N)⁻¹ * (sc z).B N ^ (2 * (sc z).d)) := by ring
      rw [hsum2]
      have hBsum : (sc z).B N ^ (sc z).d ≤
          (sc z).B N ^ (sc z).d + ((sc z).nu N)⁻¹ * (sc z).B N ^ (2 * (sc z).d) := by
        have hx : 0 ≤ ((sc z).nu N)⁻¹ * (sc z).B N ^ (2 * (sc z).d) :=
          mul_nonneg hnuinv0 hBpow2d
        linarith
      have hNusum : ((sc z).nu N)⁻¹ * (sc z).B N ^ (2 * (sc z).d) ≤
          (sc z).B N ^ (sc z).d + ((sc z).nu N)⁻¹ * (sc z).B N ^ (2 * (sc z).d) := by
        linarith
      have hXle : (128 * P * Cv * Cjl + 64 * P * Cv3 * Cconv * Cj) * (N : ℝ) ^ η *
            (sc z).B N ^ (sc z).d ≤
          (128 * P * Cv * Cjl + 64 * P * Cv3 * Cconv * Cj) * (N : ℝ) ^ η *
            ((sc z).B N ^ (sc z).d +
              ((sc z).nu N)⁻¹ * (sc z).B N ^ (2 * (sc z).d)) := by
        refine mul_le_mul_of_nonneg_left hBsum ?_
        have hcoef1 : 0 ≤ 128 * P * Cv * Cjl + 64 * P * Cv3 * Cconv * Cj := by positivity
        positivity
      have hYle : (32 * Q * Bv * Cv * Cj + 1024 * Q * Bv * Cbox * Cconv * Cj) *
            (N : ℝ) ^ η * (((sc z).nu N)⁻¹ * (sc z).B N ^ (2 * (sc z).d)) ≤
          (32 * Q * Bv * Cv * Cj + 1024 * Q * Bv * Cbox * Cconv * Cj) *
            (N : ℝ) ^ η *
            ((sc z).B N ^ (sc z).d +
              ((sc z).nu N)⁻¹ * (sc z).B N ^ (2 * (sc z).d)) := by
        refine mul_le_mul_of_nonneg_left hNusum ?_
        have hcoef2 : 0 ≤ 32 * Q * Bv * Cv * Cj +
            1024 * Q * Bv * Cbox * Cconv * Cj := by positivity
        positivity
      calc (128 * P * Cv * Cjl + 64 * P * Cv3 * Cconv * Cj) * (N : ℝ) ^ η *
              (sc z).B N ^ (sc z).d +
            (32 * Q * Bv * Cv * Cj + 1024 * Q * Bv * Cbox * Cconv * Cj) *
              (N : ℝ) ^ η *
              (((sc z).nu N)⁻¹ * (sc z).B N ^ (2 * (sc z).d))
          ≤ ((128 * P * Cv * Cjl + 64 * P * Cv3 * Cconv * Cj) +
              (32 * Q * Bv * Cv * Cj + 1024 * Q * Bv * Cbox * Cconv * Cj)) *
              (N : ℝ) ^ η *
              ((sc z).B N ^ (sc z).d +
                ((sc z).nu N)⁻¹ * (sc z).B N ^ (2 * (sc z).d)) := by
            have hsum3 : (128 * P * Cv * Cjl + 64 * P * Cv3 * Cconv * Cj) *
                (N : ℝ) ^ η *
                ((sc z).B N ^ (sc z).d +
                  ((sc z).nu N)⁻¹ * (sc z).B N ^ (2 * (sc z).d)) +
                (32 * Q * Bv * Cv * Cj + 1024 * Q * Bv * Cbox * Cconv * Cj) *
                (N : ℝ) ^ η *
                ((sc z).B N ^ (sc z).d +
                  ((sc z).nu N)⁻¹ * (sc z).B N ^ (2 * (sc z).d)) =
                ((128 * P * Cv * Cjl + 64 * P * Cv3 * Cconv * Cj) +
                (32 * Q * Bv * Cv * Cj + 1024 * Q * Bv * Cbox * Cconv * Cj)) *
                (N : ℝ) ^ η *
                ((sc z).B N ^ (sc z).d +
                  ((sc z).nu N)⁻¹ * (sc z).B N ^ (2 * (sc z).d)) := by ring
            rw [← hsum3]
            exact add_le_add hXle hYle
        _ ≤ C * (N : ℝ) ^ η *
              ((sc z).B N ^ (sc z).d +
                ((sc z).nu N)⁻¹ * (sc z).B N ^ (2 * (sc z).d)) := by
            have hsumC : 128 * P * Cv * Cjl + 64 * P * Cv3 * Cconv * Cj +
                (32 * Q * Bv * Cv * Cj + 1024 * Q * Bv * Cbox * Cconv * Cj) ≤ C := by
              dsimp only [C]
              have h0 : 0 ≤ 64 * (1 + Cv + Cv3 * Cconv) * Cj := by positivity
              linarith
            have hcoefS : 0 ≤ 128 * P * Cv * Cjl + 64 * P * Cv3 * Cconv * Cj +
                (32 * Q * Bv * Cv * Cj + 1024 * Q * Bv * Cbox * Cconv * Cj) := by
              have h1 : 0 ≤ 128 * P * Cv * Cjl := by positivity
              have h2 : 0 ≤ 64 * P * Cv3 * Cconv * Cj := by positivity
              have h3 : 0 ≤ 32 * Q * Bv * Cv * Cj := by positivity
              have h4 : 0 ≤ 1024 * Q * Bv * Cbox * Cconv * Cj := by positivity
              linarith
            have hfac : (N : ℝ) ^ η * ((sc z).B N ^ (sc z).d +
                ((sc z).nu N)⁻¹ * (sc z).B N ^ (2 * (sc z).d)) ≤
                (N : ℝ) ^ η * ((sc z).B N ^ (sc z).d +
                ((sc z).nu N)⁻¹ * (sc z).B N ^ (2 * (sc z).d)) := le_rfl
            calc ((128 * P * Cv * Cjl + 64 * P * Cv3 * Cconv * Cj) +
                  (32 * Q * Bv * Cv * Cj + 1024 * Q * Bv * Cbox * Cconv * Cj)) *
                  (N : ℝ) ^ η *
                  ((sc z).B N ^ (sc z).d +
                    ((sc z).nu N)⁻¹ * (sc z).B N ^ (2 * (sc z).d))
                = ((128 * P * Cv * Cjl + 64 * P * Cv3 * Cconv * Cj) +
                    (32 * Q * Bv * Cv * Cj + 1024 * Q * Bv * Cbox * Cconv * Cj)) *
                    ((N : ℝ) ^ η *
                      ((sc z).B N ^ (sc z).d +
                        ((sc z).nu N)⁻¹ * (sc z).B N ^ (2 * (sc z).d))) := by ring
              _ ≤ C * ((N : ℝ) ^ η *
                      ((sc z).B N ^ (sc z).d +
                        ((sc z).nu N)⁻¹ * (sc z).B N ^ (2 * (sc z).d))) := by
                  refine mul_le_mul_of_nonneg_right hsumC ?_
                  have hsumB : 0 ≤ (sc z).B N ^ (sc z).d +
                      ((sc z).nu N)⁻¹ * (sc z).B N ^ (2 * (sc z).d) := by
                    have := mul_nonneg hnuinv0 hBpow2d
                    linarith
                  positivity
              _ = C * (N : ℝ) ^ η *
                    ((sc z).B N ^ (sc z).d +
                      ((sc z).nu N)⁻¹ * (sc z).B N ^ (2 * (sc z).d)) := by ring
    -- assemble the three force-weighted bounds
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro z'
        have hrow := weighted_n2A_LU_row_le (f := f) (Φ := Φ)
          hα1 hα2 hd0 hdα hdhalf hbase hframe hχ hBpos hcpos hnupos hcB h2B1 hL0 hL1 h2BL
          hCv0 hCv30 hCconv0 hLh₁ hvisit hs hvisit3 z' (hWint_of z') (hWconv_of z')
        exact hrow.1
      · intro w
        have hcol := weighted_n2A_LU_col_le (f := f) (Φ := Φ)
          hα1 hα2 hd0 hdα hdhalf hbase hframe hχ hBpos hcpos hnupos hcB h2B1 hL0 hL1 h2BL
          hCv0 hCv30 hCconv0 hLh₁ hvisit hs hvisit3 w (hWint_of w) (hWconv_of w)
        refine hcol.1.congr ?_
        filter_upwards with z'
        rw [forceWeight_comm]
      · intro z'
        have hrow := weighted_n2A_LU_row_le (f := f) (Φ := Φ)
          hα1 hα2 hd0 hdα hdhalf hbase hframe hχ hBpos hcpos hnupos hcB h2B1 hL0 hL1 h2BL
          hCv0 hCv30 hCconv0 hLh₁ hvisit hs hvisit3 z' (hWint_of z') (hWconv_of z')
        exact hrow.2.1.trans hCA_bound
      · intro w
        have hcol := weighted_n2A_LU_col_le (f := f) (Φ := Φ)
          hα1 hα2 hd0 hdα hdhalf hbase hframe hχ hBpos hcpos hnupos hcB h2B1 hL0 hL1 h2BL
          hCv0 hCv30 hCconv0 hLh₁ hvisit hs hvisit3 w (hWint_of w) (hWconv_of w)
        have hEq : (∫ x : Phase, forceWeight α x w *
              ‖n2A α f χ ((sc z).B N) ((sc z).c N) ((sc z).nu N) ((sc z).L N) s Φ x w‖
              ∂(vlasovMeasure f s)) =
            ∫ x : Phase, forceWeight α w x *
              ‖n2A α f χ ((sc z).B N) ((sc z).c N) ((sc z).nu N) ((sc z).L N) s Φ x w‖
              ∂(vlasovMeasure f s) := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          dsimp only
          rw [forceWeight_comm]
        rw [hEq]
        exact hcol.2.1.trans hCA_bound
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro z'
        have hrow := weighted_n2A_LU_row_le (f := f) (Φ := Φ)
          hα1 hα2 hd0 hdα hdhalf hbase hframe hχ hBpos hcpos hnupos hcB h2B1 hL0 hL1 h2BL
          hCv0 hCv30 hCconv0 hLh₁ hvisit hs hvisit3 z' (hWint_of z') (hWconv_of z')
        exact hrow.2.2.1
      · intro w
        have hcol := weighted_n2A_LU_col_le (f := f) (Φ := Φ)
          hα1 hα2 hd0 hdα hdhalf hbase hframe hχ hBpos hcpos hnupos hcB h2B1 hL0 hL1 h2BL
          hCv0 hCv30 hCconv0 hLh₁ hvisit hs hvisit3 w (hWint_of w) (hWconv_of w)
        refine hcol.2.2.1.congr ?_
        filter_upwards with z'
        rw [forceWeight_comm]
      · intro z'
        have hrow := weighted_n2A_LU_row_le (f := f) (Φ := Φ)
          hα1 hα2 hd0 hdα hdhalf hbase hframe hχ hBpos hcpos hnupos hcB h2B1 hL0 hL1 h2BL
          hCv0 hCv30 hCconv0 hLh₁ hvisit hs hvisit3 z' (hWint_of z') (hWconv_of z')
        exact hrow.2.2.2.trans hCA_bound
      · intro w
        have hcol := weighted_n2A_LU_col_le (f := f) (Φ := Φ)
          hα1 hα2 hd0 hdα hdhalf hbase hframe hχ hBpos hcpos hnupos hcB h2B1 hL0 hL1 h2BL
          hCv0 hCv30 hCconv0 hLh₁ hvisit hs hvisit3 w (hWint_of w) (hWconv_of w)
        have hEq : (∫ x : Phase, forceWeight α x w *
              ‖n2LU α f χ ((sc z).B N) ((sc z).c N) ((sc z).nu N) ((sc z).L N) s Φ x w‖
              ∂(vlasovMeasure f s)) =
            ∫ x : Phase, forceWeight α w x *
              ‖n2LU α f χ ((sc z).B N) ((sc z).c N) ((sc z).nu N) ((sc z).L N) s Φ x w‖
              ∂(vlasovMeasure f s) := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          dsimp only
          rw [forceWeight_comm]
        rw [hEq]
        exact hcol.2.2.2.trans hCA_bound
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro z'
        have hrow := weighted_partialVA_row_le (f := f) (Φ := Φ)
          hα1 hα2 hd0 hdα hdhalf hbase hframe hχ hCχ0 hCχ hBpos hcpos hnupos hcB
          hBquarter_z hL0 hL1 h2BL hnu1 hCv0 hCv30 hCbox0 hCconv0 hBv0 hLh₁
          hvisit hs hvisit3 hvisitbox hposlip hvellip z' (hWint_of z') (hWconv_of z')
        exact hrow.1
      · intro w
        have hcol := weighted_partialVA_col_le (f := f) (Φ := Φ)
          hα1 hα2 hd0 hdα hdhalf hbase hframe hχ hCχ0 hCχ hBpos hcpos hnupos hcB
          hBquarter_z hL0 hL1 h2BL hnu1 hCv0 hCv30 hCbox0 hCconv0 hBv0 hLh₁
          hvisit hs hvisit3 hvisitbox hposlip hvellip w (hWint_of w) (hWconv_of w)
        refine hcol.1.congr ?_
        filter_upwards with z'
        rw [forceWeight_comm]
      · intro z'
        have hrow := weighted_partialVA_row_le (f := f) (Φ := Φ)
          hα1 hα2 hd0 hdα hdhalf hbase hframe hχ hCχ0 hCχ hBpos hcpos hnupos hcB
          hBquarter_z hL0 hL1 h2BL hnu1 hCv0 hCv30 hCbox0 hCconv0 hBv0 hLh₁
          hvisit hs hvisit3 hvisitbox hposlip hvellip z' (hWint_of z') (hWconv_of z')
        exact hrow.2.trans hCD_bound
      · intro w
        have hcol := weighted_partialVA_col_le (f := f) (Φ := Φ)
          hα1 hα2 hd0 hdα hdhalf hbase hframe hχ hCχ0 hCχ hBpos hcpos hnupos hcB
          hBquarter_z hL0 hL1 h2BL hnu1 hCv0 hCv30 hCbox0 hCconv0 hBv0 hLh₁
          hvisit hs hvisit3 hvisitbox hposlip hvellip w (hWint_of w) (hWconv_of w)
        have hEq : (∫ x : Phase, forceWeight α x w *
              ‖partialVA α f χ ((sc z).B N) ((sc z).c N) ((sc z).nu N)
                ((sc z).L N) s Φ x w‖ ∂(vlasovMeasure f s)) =
            ∫ x : Phase, forceWeight α w x *
              ‖partialVA α f χ ((sc z).B N) ((sc z).c N) ((sc z).nu N)
                ((sc z).L N) s Φ x w‖ ∂(vlasovMeasure f s) := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          dsimp only
          rw [forceWeight_comm]
        rw [hEq]
        exact hcol.2.trans hCD_bound
  · refine ⟨0, le_rfl, Eventually.of_forall ?_⟩
    intro N z hz
    exact absurd ⟨z, hz⟩ hKne
