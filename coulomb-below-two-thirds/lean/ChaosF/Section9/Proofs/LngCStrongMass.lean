module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section9.Proofs.LngASecondaryMass

/-! The launch mass of the distinguished strong-encounter witnesses. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 MeasureTheory Set Classical
open scoped ENNReal

def lngC_SM (φ : ℝ → ℝ → Phase → Phase) (N : ℕ) (t₀ : ℝ) : Set (Phase × Phase) :=
  {p | ∃ u ∈ Icc 0 (2 * sc xT N),
    ‖(ref φ t₀ u p.1).1 - (ref φ t₀ u p.2).1‖ ≤ 100 * sc (xT + xDm) N ∧
    ‖(ref φ t₀ u p.1).2 - (ref φ t₀ u p.2).2‖ ≤ 10 * sc xUm N}

/-- The cost of the distinguished strong encounter edge. -/
theorem lngC_strong_cost (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
      ∀ f : ℝ → Phase → ℝ, BaseData T pad Cf cf f →
      ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 1 ≤ N → ∀ t₀ ∈ Icc 0 T, ∀ z' : Phase,
      markLaw f t₀ {z | ∃ u ∈ Icc 0 (2 * sc xT N),
        ‖(ref φ t₀ u z).1 - (ref φ t₀ u z').1‖ ≤ 100 * sc (xT + xDm) N ∧
        ‖(ref φ t₀ u z).2 - (ref φ t₀ u z').2‖ ≤ 10 * sc xUm N} ≤
          ENNReal.ofReal (C * sc (xrho + (xD - xf)) N / N) := by
  let C := 100000000 * sp_meet_C Cf
  refine ⟨C, mul_pos (by norm_num) (sp_meet_C_pos Cf), ?_⟩
  by_cases hpad : 0 < pad
  swap
  · exact ⟨0, fun _ hf => (hpad hf.pad_pos).elim⟩
  obtain ⟨NH, hNH⟩ := sp_absorb (6 / pad) (0 - xT) (by norm_num [xT, eta])
  obtain ⟨NR, hNR⟩ := sp_absorb 10 (xUm - xDm) (by norm_num [xUm, xDm, xs, xD, xf, eta])
  refine ⟨max NH NR, ?_⟩
  intro f hf φ hφ N hN hN1 t₀ ht z'
  have hpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hscale {M a b : ℝ} (h : M ≤ (N : ℝ) ^ (b - a)) : M * sc a N ≤ sc b N := by
    unfold sc
    calc
      _ ≤ (N : ℝ) ^ (b - a) * (N : ℝ) ^ a :=
        mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hpos.le _)
      _ = _ := by rw [← Real.rpow_add hpos, sub_add_cancel]
  have hs : sc xT N ≤ pad / 6 := by
    have h := hscale (hNH N (by omega))
    have hzero : sc 0 N = 1 := Real.rpow_zero _
    rw [hzero] at h
    have hmul := mul_le_mul_of_nonneg_right h hpad.le
    have he : (6 / pad * sc xT N) * pad = 6 * sc xT N := by
      field_simp
    rw [he, one_mul] at hmul
    linarith
  have hr : 100 * sc (xT + xDm) N ≤ (10 * sc xUm N) * sc xT N := by
    have h := hscale (hNR N (by omega))
    have hT : 0 ≤ 10 * sc xT N := mul_nonneg (by norm_num) (Real.rpow_nonneg hpos.le _)
    have hmul := mul_le_mul_of_nonneg_right h hT
    have he : sc (xT + xDm) N = sc xT N * sc xDm N := Real.rpow_add hpos _ _
    rw [he]
    nlinarith only [hmul]
  have hrpos : 0 < 100 * sc (xT + xDm) N :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos hpos _)
  refine (lngA_meet_main T pad Cf cf f hf φ hφ N hN1 hs t₀ ht _ _ hrpos hr z').trans_eq ?_
  congr 1
  unfold C sc
  rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hpos.le, ← Real.rpow_mul_natCast hpos.le]
  calc
    _ = (100000000 * sp_meet_C Cf) *
        ((N : ℝ) ^ xT * (N : ℝ) ^ ((xT + xDm) * (2 : ℕ)) * (N : ℝ) ^ (xUm * (4 : ℕ))) := by ring
    _ = _ := by
      have hX : 1 + 3 * xT + 2 * xDm + 4 * xUm = xrho + (xD - xf) := by
        unfold xrho xDm xUm
        ring
      have hquot : (N : ℝ) ^ (xrho + (xD - xf) - 1) = (N : ℝ) ^ (xrho + (xD - xf)) / N := by
        rw [Real.rpow_sub hpos, Real.rpow_one]
      rw [← Real.rpow_add hpos, ← Real.rpow_add hpos, mul_div_assoc, ← hquot]
      congr 1
      congr 1
      push_cast
      linarith only [hX]


theorem lngC_strong_mass (T pad Cf cf : ℝ) (m₀ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, BaseData T pad Cf cf f →
      ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → 2 * sc xT N < pad → ∀ t₀ ∈ Icc 0 T, ∀ S : Set Phase,
        let ν := RepulsiveChaos.markLaw f t₀
        let B := lngA_B m₀ N
        let M := lngC_SM φ N t₀
        (N : ℝ) ^ 2 * (Measure.pi (fun _ : Fin 2 => ν)
          {y | y 0 ∈ S ∧ (y 0, y 1) ∈ M}).toReal ≤ C * sc (xrho + (xD - xf)) N * (N * (ν S).toReal) ∧
        (N : ℝ) ^ 3 * (Measure.pi (fun _ : Fin 3 => ν)
          {y | y 0 ∈ S ∧ (y 0, y 1) ∈ B ∧ (y 1, y 2) ∈ M}).toReal ≤
          C * sc (xrho + (xD - xf)) N * (N * (ν S).toReal) := by
  obtain ⟨b, hb, hbox⟩ := lngA_box_cost T pad Cf cf m₀
  obtain ⟨m, hm, N₀, hmeet⟩ := lngC_strong_cost T pad Cf cf
  refine ⟨(1 + b) * m, mul_pos (by linarith) hm, N₀, ?_⟩
  intro f hf φ hφ N hN₀ hN hH t₀ ht S
  let ν := RepulsiveChaos.markLaw f t₀
  let B := lngA_B m₀ N
  let M := lngC_SM φ N t₀
  have hwin : t₀ ∈ paddedWindow T pad := ⟨by linarith [ht.1, hf.pad_pos], by linarith [ht.2, hf.pad_pos]⟩
  let _ : IsProbabilityMeasure ν := (dns_markLaw_facts hf.toDensData t₀ hwin).1
  have hB : MeasurableSet B := lngA_box_measurable _ _
  have hM : MeasurableSet M := lngA_meet_measurable T pad f φ hφ hf.pad_pos hf.T_pos t₀ ht N hH _ _
  have hBcost (z : Phase) : ν {y | (z, y) ∈ B} ≤ ENNReal.ofReal (b / N) := by
    have he : {y | (z, y) ∈ B} = {y : Phase |
        ‖y.1 - z.1‖ ≤ (m₀ : ℝ) * (200 * sc (xT + xr) N) ∧
        ‖y.2 - z.2‖ ≤ (m₀ : ℝ) * (100 * sc xr N)} := by
      ext y
      simp only [B, lngA_B, mem_ofPred_eq]
      rw [norm_sub_rev z.1 y.1, norm_sub_rev z.2 y.2]
    rw [he]
    exact hbox f hf φ hφ N hN t₀ ht z
  have hMcost (z : Phase) : ν {y | (z, y) ∈ M} ≤ ENNReal.ofReal (m * sc (xrho + (xD - xf)) N / N) := by
    have he : {y | (z, y) ∈ M} = {y : Phase | ∃ u ∈ Icc 0 (2 * sc xT N),
        ‖(ref φ t₀ u y).1 - (ref φ t₀ u z).1‖ ≤ 100 * sc (xT + xDm) N ∧
        ‖(ref φ t₀ u y).2 - (ref φ t₀ u z).2‖ ≤ 10 * sc xUm N} := by
      ext y
      unfold M lngC_SM
      simp only [mem_ofPred_eq]
      constructor
      · rintro ⟨u, hu, h₁, h₂⟩
        exact ⟨u, hu, by rwa [norm_sub_rev], by rwa [norm_sub_rev]⟩
      · rintro ⟨u, hu, h₁, h₂⟩
        exact ⟨u, hu, by rwa [norm_sub_rev], by rwa [norm_sub_rev]⟩
    rw [he]
    exact hmeet f hf φ hφ N hN₀ (by omega) t₀ ht z
  obtain ⟨h₂, h₃⟩ := lngA_secondary_chain ν S B M hB hM _ _ hBcost hMcost
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hscale : 0 ≤ sc (xrho + (xD - xf)) N := Real.rpow_nonneg hn.le _
  have hb0 : 0 ≤ b / (N : ℝ) := by positivity
  have hm0 : 0 ≤ m * sc (xrho + (xD - xf)) N / (N : ℝ) := by positivity
  have h₂r := ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top ν S) ENNReal.ofReal_ne_top) h₂
  have h₃r := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (measure_ne_top ν S)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)) h₃
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hm0] at h₂r
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hb0, ENNReal.toReal_ofReal hm0] at h₃r
  have hnonneg : 0 ≤ sc (xrho + (xD - xf)) N * ((N : ℝ) * (ν S).toReal) := by positivity
  dsimp only
  change (N : ℝ) ^ 2 * _ ≤ (1 + b) * m * sc (xrho + (xD - xf)) N * (N * (ν S).toReal) ∧
    (N : ℝ) ^ 3 * _ ≤ (1 + b) * m * sc (xrho + (xD - xf)) N * (N * (ν S).toReal)
  constructor
  · calc
      _ ≤ (N : ℝ) ^ 2 * ((ν S).toReal * (m * sc (xrho + (xD - xf)) N / N)) :=
        mul_le_mul_of_nonneg_left h₂r (by positivity)
      _ = m * (sc (xrho + (xD - xf)) N * (N * (ν S).toReal)) := by field_simp [hn.ne']
      _ ≤ (1 + b) * m * (sc (xrho + (xD - xf)) N * (N * (ν S).toReal)) :=
        mul_le_mul_of_nonneg_right (by nlinarith) hnonneg
      _ = _ := by ring
  · calc
      _ ≤ (N : ℝ) ^ 3 * ((ν S).toReal * ((b / N) * (m * sc (xrho + (xD - xf)) N / N))) :=
        mul_le_mul_of_nonneg_left h₃r (by positivity)
      _ = (b * m) * (sc (xrho + (xD - xf)) N * (N * (ν S).toReal)) := by field_simp [hn.ne']
      _ ≤ (1 + b) * m * (sc (xrho + (xD - xf)) N * (N * (ν S).toReal)) :=
        mul_le_mul_of_nonneg_right (by nlinarith) hnonneg
      _ = _ := by ring

end ChaosF.Proofs
