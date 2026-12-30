module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section9.Proofs.LngABoxCost
public import ChaosF.Section9.Proofs.LngAMeet
public import ChaosF.Section9.Proofs.LngAChain

/-! # Part F, Section 9: mass of the two secondary witness types -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 MeasureTheory Set
open scoped ENNReal

def lngA_B (m₀ N : ℕ) : Set (Phase × Phase) := {q |
  ‖q.1.1 - q.2.1‖ ≤ (m₀ : ℝ) * (200 * sc (xT + xr) N) ∧
  ‖q.1.2 - q.2.2‖ ≤ (m₀ : ℝ) * (100 * sc xr N)}

def lngA_M (φ : ℝ → ℝ → Phase → Phase) (N : ℕ) (t₀ : ℝ) : Set (Phase × Phase) :=
  {p | ∃ u ∈ Icc 0 (2 * sc xT N),
    ‖(ref φ t₀ u p.1).1 - (ref φ t₀ u p.2).1‖ ≤ 100 * sc (xT + xD) N ∧
    ‖(ref φ t₀ u p.1).2 - (ref φ t₀ u p.2).2‖ ≤ 10 * sc xs N}

theorem lngA_secondary_mass (T pad Cf cf : ℝ) (m₀ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, BaseData T pad Cf cf f →
      ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → 2 * sc xT N < pad → ∀ t₀ ∈ Icc 0 T, ∀ S : Set Phase,
        let ν := RepulsiveChaos.markLaw f t₀
        let B := lngA_B m₀ N
        let M := lngA_M φ N t₀
        (N : ℝ) ^ 2 * (Measure.pi (fun _ : Fin 2 => ν)
          {y | y 0 ∈ S ∧ (y 0, y 1) ∈ M}).toReal ≤ C * sc xrho N * (N * (ν S).toReal) ∧
        (N : ℝ) ^ 3 * (Measure.pi (fun _ : Fin 3 => ν)
          {y | y 0 ∈ S ∧ (y 0, y 1) ∈ B ∧ (y 1, y 2) ∈ M}).toReal ≤
          C * sc xrho N * (N * (ν S).toReal) := by
  obtain ⟨b, hb, hbox⟩ := lngA_box_cost T pad Cf cf m₀
  obtain ⟨m, hm, N₀, hmeet⟩ := lngA_secondary_cost T pad Cf cf
  refine ⟨(1 + b) * m, mul_pos (by linarith) hm, N₀, ?_⟩
  intro f hf φ hφ N hN₀ hN hH t₀ ht S
  let ν := RepulsiveChaos.markLaw f t₀
  let B := lngA_B m₀ N
  let M := lngA_M φ N t₀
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
  have hMcost (z : Phase) : ν {y | (z, y) ∈ M} ≤ ENNReal.ofReal (m * sc xrho N / N) := by
    have he : {y | (z, y) ∈ M} = {y : Phase | ∃ u ∈ Icc 0 (2 * sc xT N),
        ‖(ref φ t₀ u y).1 - (ref φ t₀ u z).1‖ ≤ 100 * sc (xT + xD) N ∧
        ‖(ref φ t₀ u y).2 - (ref φ t₀ u z).2‖ ≤ 10 * sc xs N} := by
      ext y
      unfold M lngA_M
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
  have hscale : 0 ≤ sc xrho N := Real.rpow_nonneg hn.le _
  have hb0 : 0 ≤ b / (N : ℝ) := by positivity
  have hm0 : 0 ≤ m * sc xrho N / (N : ℝ) := by positivity
  have h₂r := ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top ν S) ENNReal.ofReal_ne_top) h₂
  have h₃r := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (measure_ne_top ν S)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)) h₃
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hm0] at h₂r
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hb0, ENNReal.toReal_ofReal hm0] at h₃r
  have hnonneg : 0 ≤ sc xrho N * ((N : ℝ) * (ν S).toReal) := by positivity
  dsimp only
  change (N : ℝ) ^ 2 * _ ≤ (1 + b) * m * sc xrho N * (N * (ν S).toReal) ∧
    (N : ℝ) ^ 3 * _ ≤ (1 + b) * m * sc xrho N * (N * (ν S).toReal)
  constructor
  · calc
      _ ≤ (N : ℝ) ^ 2 * ((ν S).toReal * (m * sc xrho N / N)) :=
        mul_le_mul_of_nonneg_left h₂r (by positivity)
      _ = m * (sc xrho N * (N * (ν S).toReal)) := by field_simp [hn.ne']
      _ ≤ (1 + b) * m * (sc xrho N * (N * (ν S).toReal)) :=
        mul_le_mul_of_nonneg_right (by nlinarith) hnonneg
      _ = _ := by ring
  · calc
      _ ≤ (N : ℝ) ^ 3 * ((ν S).toReal * ((b / N) * (m * sc xrho N / N))) :=
        mul_le_mul_of_nonneg_left h₃r (by positivity)
      _ = (b * m) * (sc xrho N * (N * (ν S).toReal)) := by field_simp [hn.ne']
      _ ≤ (1 + b) * m * (sc xrho N * (N * (ν S).toReal)) :=
        mul_le_mul_of_nonneg_right (by nlinarith) hnonneg
      _ = _ := by ring

end ChaosF.Proofs
