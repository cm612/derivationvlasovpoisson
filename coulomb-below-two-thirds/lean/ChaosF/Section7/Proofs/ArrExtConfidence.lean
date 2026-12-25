module

public import ChaosF.Section7.Proofs.TasmScale
public import ChaosF.Section3.Proofs.SparseCells

/-! # Confidence and deviation scales for the exterior impulse -/

@[expose] public section
namespace ChaosF.Proofs

private theorem arr_ext_confidence_length (a : ℝ) (ha : 0 < a) :
    ∃ n : ℕ, ∀ N ≥ n, 2 ≤ N ∧ (a+2)*likelihoodScale N*sch1 N ≤ 1 := by
  obtain ⟨n,hn⟩ := tasm_pow_le (a+2) (-119268) 0 (by norm_num)
  refine ⟨max 2 n, fun N hN => ⟨by omega, ?_⟩⟩
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr (by omega)
  have he : likelihoodScale N * sch1 N = powScale (-119268) N := by
    rw [likelihoodScale_eq, sch1]
    simp only [powScale, ← Real.rpow_add hp]
    congr 1
    push_cast
    ring
  rw [mul_assoc, he]
  simpa [powScale] using hn N (by omega)

theorem arr_ext_confidence (a C D : ℝ) (ha : 0<a) (hC : 0<C) (hD : 0<D) :
    ∃ K : ℝ, 0<K ∧ ∃ n : ℕ, ∀ (N : ℕ), n ≤ N → ∀ h : ℝ,
      charge N ≤ h → h ≤ sch1 N →
      let t := (a+2)*likelihoodScale N
      let B := C*charge N*h
      1 ≤ t ∧ 2*Real.exp (-t) ≤ Real.exp (-(a*likelihoodScale N)) ∧
        D*logScale N^3*Real.sqrt (charge N*h)+16*(Real.sqrt (t*((N:ℝ)*B^2))+t*B) ≤
          K*logScale N^3*Real.sqrt (charge N*h) := by
  obtain ⟨n,hn⟩ := arr_ext_confidence_length a ha
  refine ⟨D+32*C, by positivity, n, ?_⟩
  intro N hN h hqh hh t B
  obtain ⟨hN₂, hlen⟩ := hn N hN
  have hN₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hNp := zero_lt_one.trans_le hN₁
  have hp : 1 ≤ likelihoodScale N := by
    rw [likelihoodScale_eq]
    exact Real.one_le_rpow hN₁ (by norm_num [eta])
  have ht : 1 ≤ t := by
    dsimp [t]
    exact one_le_mul_of_one_le_of_one_le (by linarith) hp
  have ht₀ : 0 ≤ t := zero_le_one.trans ht
  have hth : t*h ≤ 1 := (mul_le_mul_of_nonneg_left hh ht₀).trans hlen
  have hq : 0 < charge N := inv_pos.mpr hNp
  have hh₀ := hq.le.trans hqh
  let R := Real.sqrt (charge N*h)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hR₂ : R^2 = charge N*h := Real.sq_sqrt (by positivity)
  have hqR : charge N ≤ R := by
    have hq₂ := mul_le_mul_of_nonneg_left hqh hq.le
    nlinarith only [hq₂,hR₂,sq_nonneg (R-charge N),hR,hq.le]
  have htB : t*B ≤ C*R := by
    have hb := mul_le_mul_of_nonneg_left hth (mul_nonneg hC.le hq.le)
    have hc := mul_le_mul_of_nonneg_left hqR hC.le
    dsimp [B]
    nlinarith only [hb,hc]
  have hvar : t*((N:ℝ)*B^2) = (t*h)*(C*R)^2 := by
    dsimp [B]
    simp only [mul_pow, hR₂]
    unfold charge
    field_simp
  have hstd : Real.sqrt (t*((N:ℝ)*B^2)) ≤ C*R := by
    rw [hvar]
    calc
      _ ≤ Real.sqrt ((C*R)^2) :=
        Real.sqrt_le_sqrt (mul_le_of_le_one_left (sq_nonneg _) hth)
      _ = _ := Real.sqrt_sq (by positivity)
  have hlog : 1 ≤ logScale N^3 := one_le_pow₀ (st_logScale_one hN₂)
  refine ⟨ht, ?_, ?_⟩
  · have hexp : 2 ≤ Real.exp (2*likelihoodScale N) :=
      (show (2:ℝ) ≤ 2*likelihoodScale N+1 by linarith).trans (Real.add_one_le_exp _)
    calc
      _ ≤ Real.exp (2*likelihoodScale N)*Real.exp (-t) :=
        mul_le_mul_of_nonneg_right hexp (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [t]; ring
  · change D*logScale N^3*R + 16*(Real.sqrt (t*((N:ℝ)*B^2))+t*B) ≤ _
    have hCR := mul_le_mul_of_nonneg_right hlog (show 0 ≤ C*R by positivity)
    change _ ≤ (D+32*C)*logScale N^3*R
    nlinarith only [hstd,htB,hCR]

end ChaosF.Proofs
