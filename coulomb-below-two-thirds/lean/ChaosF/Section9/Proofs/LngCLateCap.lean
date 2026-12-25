module

public import ChaosF.Section9.Proofs.LngCPushCap
public import ChaosF.Section9.Proofs.LngCPartNum
public import ChaosF.Section3.Proofs.SparseCells

/-! Absorb the catalogue and mean bounds used in the late-source count. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (sc)
open S9

theorem lngC_late_cap (P : Pm) (hκ : 0<P.κ ∧ P.κ≤1/1000000000)
    (hC : 0<P.C) (θ : ℝ) (hθ : 0<θ) :
    ∃ ξ : ℝ, 0<ξ ∧ ξ≤1 ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, 2≤N → ∀ k l M : ℝ,
      likelihoodScale N ≤ k → l ≤ (ξ + 2 * sc (-(2*P.κ)) N)*k →
      M ≤ sc (-(2*P.κ)) N*k → cap (N:=N) P l M ≤ θ*k := by
  let ξ := min 1 (θ/(4*P.C))
  have hξ : 0 < ξ := lt_min zero_lt_one (by positivity)
  have hξC : P.C * ξ ≤ θ/4 := by
    have h := (le_div_iff₀ (show 0 < 4 * P.C by positivity)).mp (min_le_right 1 (θ/(4*P.C)))
    dsimp only [ξ]
    linarith
  obtain ⟨N₀, hcap⟩ := lngC_push_cap P hκ.1 hC (θ/4) (by positivity)
  refine ⟨ξ, hξ, min_le_left _ _, N₀, ?_⟩
  intro N hN₀ hN k l M hk hl hM
  let s := sc (-(2*P.κ)) N * k
  have hp₀ : 0 ≤ likelihoodScale N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hk₀ : 0 ≤ k := hp₀.trans hk
  have hs₀ : 0 ≤ s := mul_nonneg (dps_sc_pos hN _).le hk₀
  have h₁ := hcap N hN₀ hN k s M hk le_rfl hM
  have h₂ := hcap N hN₀ hN k s 0 hk le_rfl hs₀
  have hξk := mul_le_mul_of_nonneg_right hξC hk₀
  have hp := div_nonneg hp₀ (zero_le_one.trans (st_logScale_one hN))
  have hsum : cap (N:=N) P l M ≤ P.C * (ξ*k) + cap (N:=N) P s M + cap (N:=N) P s 0 := by
    unfold cap
    have hh := mul_le_mul_of_nonneg_left hl hC.le
    have hh' := mul_nonneg hC.le hp
    dsimp only [s]
    rw [mul_zero, add_zero]
    linarith
  calc
    _ ≤ _ := hsum
    _ ≤ (θ/4)*k + (θ/4)*k + (θ/4)*k := add_le_add (add_le_add (by linarith) h₁) h₂
    _ ≤ _ := by nlinarith [mul_nonneg hθ.le hk₀]

lemma lngC_late_products {N : ℕ} (hN : 2≤N) (P : Pm)
    (hκ : 0<P.κ ∧ P.κ≤1/1000000000) (h16 : 16≤sc (1/1000) N) :
    let y := sc (xT+xD) N
    let V := sc xVd N
    let f := sc (75/1000) N
    let m := sc (-85/1000) N
    let s := sc (-(2*P.κ)) N
    f*(N*sc xT N*y^2*V^4) ≤ s ∧ f*m≤s ∧ (N*sc xT N^3*V^6)*m≤s ∧
      16*(P.Lv N)^2*(m*sc (12/1000) N)≤s := by
  intro y V f m s
  have hN₁ : 1 ≤ N := by omega
  have hNsc : sc 1 N = (N:ℝ) := by simp [sc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold f y V s
    rw [← hNsc]
    simp only [lngC_part_pow hN, lngC_part_mul hN, Nat.cast_ofNat]
    apply dps_sc_mono hN₁
    norm_num [xT, xD, xVd, eta]
    linarith [hκ.2]
  · unfold f m s
    rw [lngC_part_mul hN]
    apply dps_sc_mono hN₁
    linarith [hκ.2]
  · unfold V m s
    rw [← hNsc]
    simp only [lngC_part_pow hN, lngC_part_mul hN, Nat.cast_ofNat]
    apply dps_sc_mono hN₁
    norm_num [xT, xVd, eta]
    linarith [hκ.2]
  · change 16 * (sc (P.κ/20) N)^2 * (sc (-85/1000) N * sc (12/1000) N) ≤ _
    rw [mul_assoc]
    simp only [lngC_part_pow hN, lngC_part_mul hN, Nat.cast_ofNat]
    exact lngC_part_absorb hN h16 (by linarith [hκ.2])

end ChaosF.Proofs
