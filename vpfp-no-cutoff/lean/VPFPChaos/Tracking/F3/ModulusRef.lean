module

public import VPFPChaos.Tracking.F3.Modulus
public import VPFPChaos.Tracking.RefData

/-!
# Block F3: modulus before exit under `RefData` plus a time-Hölder field

The existing `trkF3_modulus_bound` in `F3/Modulus.lean` is stated for `IsData` and uses
`trkS3Holder_proved` for the uniform `1/4`-Hölder time modulus of the reference field `E`.
Under the repaired `trkP3_RefData` only the defect bound `‖K * ρ_t - E_t‖ ≤ C₀' N^{-1/3}`
is available; at the mesh step `N^{-5}` this defect exceeds `h^{1/4} = N^{-5/4}`, so the
modulus conjunct needs an explicit time-Hölder field for `E` (see
`F3_INTERFACE_AUDIT.md`).

This file proves the modulus conjunct in the form needed after that repair:
if `E` has a uniform `1/4`-Hölder time modulus with constant `CS` (independent of `N`),
then `trkF3_modulusOK` holds with a constant `C` depending on `CS` and the data constants,
uniformly in `N, ν, fIn, W, E, γ, C₀', b, M0, Z`.

Main declaration: `trkF3_modulus_bound_of_refdata`.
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

/-- **Modulus before exit under `RefData` and a time-Hölder field.** -/
theorem trkF3_modulus_bound_of_refdata
    (T C0 m κ : ℝ) (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (φ : Pos → ℝ) (hφ : trkF1_Mollifier φ) (CS : ℝ) (hCS : 0 ≤ CS) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (C₀' ν : ℝ) (N : ℕ), 0 < C₀' → 2 ≤ N → 0 ≤ ν → ν ≤ 1 →
        ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
          (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
          trkP3_RefData T C0 m κ ν C₀' N fIn W E γ →
          (∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos,
            ‖E s x - E t x‖ ≤ CS * |s - t| ^ (1 / 4 : ℝ)) →
          ∀ (n : ℕ), (n : ℝ) ≤ (N : ℝ) →
          ∀ (b M0 : ℝ), 0 < b → 0 < M0 →
          ∀ Z : Config n × Noise n → ℝ → Config n,
            (∀ᵐ ω ∂(sampleLaw n fIn W), trkF1_IsSolN N ν T ω.1 ω.2 (Z ω)) →
            ∀ᵐ ω ∂(sampleLaw n fIn W), trkF3_modulusOK φ m N b M0 T E C (Z ω) := by
  obtain ⟨CK, hCK0, hCK⟩ := trkF3_Ka_lipschitz φ hφ
  let K0 : ℝ := 2 * Real.exp 1 + 4
  have hK0pos : 0 < K0 := by
    dsimp [K0]
    linarith [Real.exp_pos 1]
  let C : ℝ := max CS (2 * CK + K0 * max C0 0 + 1)
  have hsecond_pos : 0 < 2 * CK + K0 * max C0 0 + 1 := by
    have hmax : 0 ≤ max C0 0 := le_max_right _ _
    nlinarith [hCK0, hK0pos, hmax]
  have hCpos : 0 < C := lt_of_lt_of_le hsecond_pos (le_max_right _ _)
  refine ⟨C, hCpos, ?_⟩
  intro C₀' ν N hC₀' hN hν0 hν1 fIn W E γ hData hTime n hnN b M0 hb hM0 Z hZ
  have hC0nn : 0 ≤ C0 := by
    have h := hData.field_le 0 ⟨le_rfl, hT.le⟩ 0
    exact (norm_nonneg _).trans h
  have hC0max : 0 ≤ max C0 0 := le_max_right _ _
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hapos : 0 < trkF1_a N := VPFPChaos.Tracking.F2.trkF2_a_pos N hN
  have ha_cube := trkF3_a_cube_le N hN
  have hC_ge_CS : CS ≤ C := le_max_left _ _
  have hC_ge_K : 2 * CK + K0 * max C0 0 + 1 ≤ C := le_max_right _ _
  have hC_nn : 0 ≤ C := hCpos.le
  filter_upwards [hZ] with ω hsol
  intro i s t hs ht hsτ htτ
  have hs0 : 0 ≤ s := hs.1
  have hsT : s ≤ T := hs.2
  have ht0 : 0 ≤ t := ht.1
  have htT : t ≤ T := ht.2
  let a : ℝ := trkF1_a N
  have ha_ne : a ≠ 0 := hapos.ne'
  -- position increments at uniform rate `N`
  have hposdiff : ∀ j : Fin n,
      ‖(Z ω t j).1 - (Z ω s j).1‖ ≤ (N : ℝ) * |t - s| := by
    intro j
    rcases le_total s t with hst | hts
    · have h := trkF3_pos_diff_le (φ := φ) (m := m) (N := N) (ν := ν) (b := b)
        (M0 := M0) (T := T) (E := E) hsol hs0 hsT ht0 htT hst hsτ htτ j
      have habs : |t - s| = t - s := abs_of_nonneg (by linarith)
      rw [habs]
      exact h
    · have h := trkF3_pos_diff_le (φ := φ) (m := m) (N := N) (ν := ν) (b := b)
        (M0 := M0) (T := T) (E := E) hsol ht0 htT hs0 hsT hts htτ hsτ j
      have habs : |t - s| = s - t := by
        rw [abs_of_nonpos (by linarith)]
        ring
      rw [habs, norm_sub_rev]
      exact h
  have hxt_xs := hposdiff i
  -- split the difference of the regular fields
  let xt : Pos := (Z ω t i).1
  let xs : Pos := (Z ω s i).1
  have hc_split : trkF1_c φ a N E (Z ω) t i - trkF1_c φ a N E (Z ω) s i =
      ((N : ℝ)⁻¹ • ∑ j : Fin n,
          (trkF1_Ka φ a (xt - (Z ω t j).1) - trkF1_Ka φ a (xs - (Z ω s j).1)))
        - (E t xt - E s xs) := by
    dsimp only [a, xt, xs]
    unfold trkF1_c trkF1_D
    rw [Finset.sum_sub_distrib, smul_sub]
    abel
  -- bound the kernel sum
  have hKa_bound : ∀ j : Fin n,
      ‖trkF1_Ka φ a (xt - (Z ω t j).1) - trkF1_Ka φ a (xs - (Z ω s j).1)‖ ≤
        CK * a ^ (-(3 : ℝ)) * (2 * ((N : ℝ) * |t - s|)) := by
    intro j
    have hlip := hCK a hapos (xt - (Z ω t j).1) (xs - (Z ω s j).1)
    have hdist : ‖(xt - (Z ω t j).1) - (xs - (Z ω s j).1)‖ ≤
        ‖xt - xs‖ + ‖(Z ω t j).1 - (Z ω s j).1‖ := by
      have heq : (xt - (Z ω t j).1) - (xs - (Z ω s j).1) =
          (xt - xs) - ((Z ω t j).1 - (Z ω s j).1) := by abel
      rw [heq]
      exact norm_sub_le _ _
    have hsum_le : ‖xt - xs‖ + ‖(Z ω t j).1 - (Z ω s j).1‖ ≤
        2 * ((N : ℝ) * |t - s|) := by
      have h := hposdiff j
      dsimp only [xt, xs]
      linarith [hxt_xs]
    exact hlip.trans (mul_le_mul_of_nonneg_left (hdist.trans hsum_le)
      (mul_nonneg hCK0 (Real.rpow_nonneg hapos.le _)))
  have hsum_norm : ‖(N : ℝ)⁻¹ • ∑ j : Fin n,
      (trkF1_Ka φ a (xt - (Z ω t j).1) - trkF1_Ka φ a (xs - (Z ω s j).1))‖ ≤
      2 * CK * ((N : ℝ) * a ^ (-(3 : ℝ)) * |t - s|) := by
    let c0 : ℝ := CK * a ^ (-(3 : ℝ)) * (2 * ((N : ℝ) * |t - s|))
    have hc0_nn : 0 ≤ c0 := by
      dsimp [c0]
      have h1 : 0 ≤ CK * a ^ (-(3 : ℝ)) :=
        mul_nonneg hCK0 (Real.rpow_nonneg hapos.le _)
      positivity
    have hstep1 : ‖∑ j : Fin n,
        (trkF1_Ka φ a (xt - (Z ω t j).1) - trkF1_Ka φ a (xs - (Z ω s j).1))‖ ≤
        (n : ℝ) * c0 := by
      calc ‖∑ j : Fin n,
          (trkF1_Ka φ a (xt - (Z ω t j).1) - trkF1_Ka φ a (xs - (Z ω s j).1))‖
          ≤ ∑ j : Fin n,
              ‖trkF1_Ka φ a (xt - (Z ω t j).1) - trkF1_Ka φ a (xs - (Z ω s j).1)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _j : Fin n, c0 := Finset.sum_le_sum fun j _ => hKa_bound j
        _ = (n : ℝ) * c0 := by simp
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNpos)]
    calc (N : ℝ)⁻¹ * ‖∑ j : Fin n,
          (trkF1_Ka φ a (xt - (Z ω t j).1) - trkF1_Ka φ a (xs - (Z ω s j).1))‖
        ≤ (N : ℝ)⁻¹ * ((n : ℝ) * c0) :=
          mul_le_mul_of_nonneg_left hstep1 (inv_pos.mpr hNpos).le
      _ = ((n : ℝ) / (N : ℝ)) * c0 := by field_simp [hNpos.ne']
      _ ≤ 1 * c0 := by
          refine mul_le_mul_of_nonneg_right ?_ hc0_nn
          rw [div_le_one hNpos]
          exact hnN
      _ = 2 * CK * ((N : ℝ) * a ^ (-(3 : ℝ)) * |t - s|) := by
          dsimp [c0]
          ring
  -- bound the field difference
  have hE_time : ‖E t xt - E s xt‖ ≤ CS * |t - s| ^ (1 / 4 : ℝ) := by
    have h := hTime s hs t ht xt
    rw [abs_sub_comm] at h
    have hneg : E t xt - E s xt = -(E s xt - E t xt) := by abel
    rw [hneg, norm_neg]
    exact h
  have hE_space : ‖E s xt - E s xs‖ ≤ C0 * ‖xt - xs‖ :=
    hData.field_lip s hs xt xs
  have hE_bound : ‖E t xt - E s xs‖ ≤
      CS * |t - s| ^ (1 / 4 : ℝ) + K0 * max C0 0 * ((N : ℝ) * a ^ (-(3 : ℝ)) * |t - s|) := by
    have hsplit : E t xt - E s xs = (E t xt - E s xt) + (E s xt - E s xs) := by abel
    rw [hsplit]
    have h1 := norm_add_le (E t xt - E s xt) (E s xt - E s xs)
    have h2 : ‖E s xt - E s xs‖ ≤ max C0 0 * ‖xt - xs‖ := by
      have hC0le : C0 ≤ max C0 0 := le_max_left _ _
      exact hE_space.trans (mul_le_mul_of_nonneg_right hC0le (norm_nonneg _))
    have h3 : ‖xt - xs‖ ≤ (N : ℝ) * |t - s| := by
      dsimp only [xt, xs]
      exact hxt_xs
    have hsp : max C0 0 * ‖xt - xs‖ ≤
        max C0 0 * ((N : ℝ) * |t - s|) :=
      mul_le_mul_of_nonneg_left h3 hC0max
    have hNa : (N : ℝ) * |t - s| ≤
        K0 * ((N : ℝ) * a ^ (-(3 : ℝ)) * |t - s|) := by
      have hrpow : (a) ^ 3 * a ^ (-(3 : ℝ)) = 1 := by
        rw [← Real.rpow_natCast a 3, ← Real.rpow_add hapos]
        norm_num
      have habs_nn : 0 ≤ |t - s| := abs_nonneg _
      calc (N : ℝ) * |t - s|
          = (a ^ 3 * a ^ (-(3 : ℝ))) * ((N : ℝ) * |t - s|) := by
            rw [hrpow, one_mul]
        _ = a ^ 3 * ((N : ℝ) * a ^ (-(3 : ℝ)) * |t - s|) := by ring
        _ ≤ K0 * ((N : ℝ) * a ^ (-(3 : ℝ)) * |t - s|) := by
            refine mul_le_mul_of_nonneg_right ha_cube ?_
            positivity
    have hsp2 : max C0 0 * ((N : ℝ) * |t - s|) ≤
        K0 * max C0 0 * ((N : ℝ) * a ^ (-(3 : ℝ)) * |t - s|) := by
      calc max C0 0 * ((N : ℝ) * |t - s|)
          ≤ max C0 0 * (K0 * ((N : ℝ) * a ^ (-(3 : ℝ)) * |t - s|)) :=
            mul_le_mul_of_nonneg_left hNa hC0max
        _ = K0 * max C0 0 * ((N : ℝ) * a ^ (-(3 : ℝ)) * |t - s|) := by ring
    calc ‖(E t xt - E s xt) + (E s xt - E s xs)‖
        ≤ ‖E t xt - E s xt‖ + ‖E s xt - E s xs‖ := h1
      _ ≤ CS * |t - s| ^ (1 / 4 : ℝ) +
            max C0 0 * ((N : ℝ) * |t - s|) := by
          exact add_le_add hE_time (h2.trans hsp)
      _ ≤ CS * |t - s| ^ (1 / 4 : ℝ) +
            K0 * max C0 0 * ((N : ℝ) * a ^ (-(3 : ℝ)) * |t - s|) := by
          exact add_le_add_right hsp2 _
  -- assemble
  rw [hc_split]
  have hsub := norm_sub_le
    ((N : ℝ)⁻¹ • ∑ j : Fin n,
      (trkF1_Ka φ a (xt - (Z ω t j).1) - trkF1_Ka φ a (xs - (Z ω s j).1)))
    (E t xt - E s xs)
  have hA_nn : 0 ≤ (N : ℝ) * a ^ (-(3 : ℝ)) * |t - s| := by
    have := Real.rpow_nonneg hapos.le (-(3 : ℝ))
    positivity
  have hB_nn : 0 ≤ |t - s| ^ (1 / 4 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
  have hcoefA : 2 * CK + K0 * max C0 0 ≤ C := by
    have hprod : 0 ≤ K0 * max C0 0 := mul_nonneg hK0pos.le hC0max
    linarith [hC_ge_K]
  have hcoefB : CS ≤ C := hC_ge_CS
  have htotal : ‖(N : ℝ)⁻¹ • ∑ j : Fin n,
      (trkF1_Ka φ a (xt - (Z ω t j).1) - trkF1_Ka φ a (xs - (Z ω s j).1))‖ +
      ‖E t xt - E s xs‖ ≤
      2 * CK * ((N : ℝ) * a ^ (-(3 : ℝ)) * |t - s|) +
        (CS * |t - s| ^ (1 / 4 : ℝ) +
          K0 * max C0 0 * ((N : ℝ) * a ^ (-(3 : ℝ)) * |t - s|)) :=
    add_le_add hsum_norm hE_bound
  have hsumle : ‖(N : ℝ)⁻¹ • ∑ j : Fin n,
        (trkF1_Ka φ a (xt - (Z ω t j).1) - trkF1_Ka φ a (xs - (Z ω s j).1)) -
        (E t xt - E s xs)‖ ≤
      C * ((N : ℝ) * a ^ (-(3 : ℝ)) * |t - s|) +
        C * |t - s| ^ (1 / 4 : ℝ) := by
    refine hsub.trans ?_
    have h1 : (2 * CK + K0 * max C0 0) * ((N : ℝ) * a ^ (-(3 : ℝ)) * |t - s|) +
        CS * |t - s| ^ (1 / 4 : ℝ) ≤
        C * ((N : ℝ) * a ^ (-(3 : ℝ)) * |t - s|) +
          C * |t - s| ^ (1 / 4 : ℝ) := by
      have hleA := mul_le_mul_of_nonneg_right hcoefA hA_nn
      have hleB := mul_le_mul_of_nonneg_right hcoefB hB_nn
      linarith
    calc ‖(N : ℝ)⁻¹ • ∑ j : Fin n,
          (trkF1_Ka φ a (xt - (Z ω t j).1) - trkF1_Ka φ a (xs - (Z ω s j).1))‖ +
          ‖E t xt - E s xs‖
        ≤ 2 * CK * ((N : ℝ) * a ^ (-(3 : ℝ)) * |t - s|) +
            (CS * |t - s| ^ (1 / 4 : ℝ) +
              K0 * max C0 0 * ((N : ℝ) * a ^ (-(3 : ℝ)) * |t - s|)) := htotal
      _ = (2 * CK + K0 * max C0 0) * ((N : ℝ) * a ^ (-(3 : ℝ)) * |t - s|) +
            CS * |t - s| ^ (1 / 4 : ℝ) := by ring
      _ ≤ C * ((N : ℝ) * a ^ (-(3 : ℝ)) * |t - s|) +
            C * |t - s| ^ (1 / 4 : ℝ) := h1
  have hEq : C * ((N : ℝ) * a ^ (-(3 : ℝ)) * |t - s|) +
        C * |t - s| ^ (1 / 4 : ℝ) =
      C * ((N : ℝ) * a ^ (-(3 : ℝ)) * |t - s| + |t - s| ^ (1 / 4 : ℝ)) := by
    ring
  exact hsumle.trans (le_of_eq hEq)


end VPFPChaos.Tracking.F3
