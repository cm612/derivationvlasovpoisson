module

public import RieszChaos.ProofsB.SoftReverse.RvsEndFin
public import RieszChaos.ProofsB.SoftReverse.RvsWirNum
public import RieszChaos.ProofsB.SoftReverse.RvsAsmHp

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Topology Set RieszChaos

namespace RieszChaos.ProofsB

lemma rvsEnd_rvsHS_nonneg {m : ℕ} (S : RvsV m →L[ℝ] RvsV m) : 0 ≤ rvsHS S := by
  unfold rvsHS
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

/-- Finite case of the operator limits for `rvsAsmSeq` (feeds `rvsEnd_fin_lim`). -/
theorem rvsEnd_fin_ops (A : rvsAsmSeq) (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
    (hφ100 : ∀ j, 100 ≤ φ j) (hkl : ∀ j, (A.k j : ℝ) + (A.l j : ℝ) = (φ j : ℝ))
    (hkφ : ∀ j, A.k j ≤ φ j)
    (T C c a σ : ℝ) (hC : 0 ≤ C) (hc : 0 < c) (hT : T ≤ 1)
    (tt ℓ b x : ℕ → ℝ)
    (ht0 : ∀ j, 0 ≤ tt j) (htT : ∀ j, tt j ≤ T) (hcb : ∀ j, c * tt j ≤ b j)
    (hℓ1 : ∀ j, 1 ≤ ℓ j) (hℓ : Tendsto ℓ atTop atTop)
    (hH2 : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      |x j ^ 2 - 4 * ℓ j * b j| ≤ ε * (1 + tt j * ℓ j))
    (hlim : Tendsto (fun j => ((A.k j : ℝ) / (φ j : ℝ)) * Real.sqrt (ℓ j * b j)) atTop (𝓝 a))
    (hx0 : ∀ j, 0 ≤ x j) (hxsq : ∀ j, x j ^ 2 ≤ (1 / 20000) * Real.log (φ j))
    (d : ∀ j, RvsV (A.m j) →L[ℝ] RvsV (A.m j))
    (hd : ∀ j, (1 + d j) * (1 + A.h j) = 1)
    (hu : ∀ j, |Real.sqrt (rvsHS (d j)) - x j| ≤ 1 / (φ j : ℝ))
    (hnh : ∀ j, ‖A.h j‖ ≤ C * tt j + 1 / (φ j : ℝ)) :
    Tendsto (fun j => rvsHS (A.hp j)) atTop (𝓝 (4 * a ^ 2)) ∧
      Tendsto (fun j => ‖A.hp j‖) atTop (𝓝 0) := by
  have hφpos : ∀ j, (0 : ℝ) < φ j := fun j => by
    exact_mod_cast (show 0 < φ j from by have := hφ100 j; omega)
  have hpk : ∀ j, (0 : ℝ) ≤ (A.k j : ℝ) / (φ j : ℝ) := fun j =>
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hp1 : ∀ j, (A.k j : ℝ) / (φ j : ℝ) ≤ 1 := fun j =>
    (div_le_one (hφpos j)).mpr (by exact_mod_cast hkφ j)
  have hp0' : ∀ j, (0 : ℝ) < (A.k j : ℝ) / (φ j : ℝ) := fun j =>
    div_pos (by exact_mod_cast A.hk j) (hφpos j)
  obtain ⟨hHn, hpt⟩ := rvs_wir_num_fin (fun j => (A.k j : ℝ) / (φ j : ℝ)) ℓ b tt
    (fun j => x j ^ 2) T c a hc hT hp0' hp1 hℓ1 hℓ ht0 htT hcb hH2 hlim
  refine rvsEnd_fin_lim φ hφ (fun j => by have := hφ100 j; omega)
    (fun j => (A.k j : ℝ) / (φ j : ℝ)) tt x (fun j => rvsHS (d j)) (fun j => rvsHS (A.hp j))
    (fun j => ‖A.h j‖) (fun j => ‖A.hp j‖) a C hC hpk hp1 hpt hx0 hxsq hHn
    (fun j => rvsEnd_rvsHS_nonneg (d j)) hu (fun j => norm_nonneg _) hnh ?_ (fun j => norm_nonneg _) ?_
  · intro j
    have hsp := (A.hp_spec j).2.1
    rw [hkl j] at hsp
    exact rvsAsm_hp_vs_D (A.h j) (A.hp j) (d j) (fun x y => (A.hsym j x y).symm) (A.hop j)
      _ (hpk j) (hp1 j) hsp (hd j)
  · intro j
    have hsp := (A.hp_spec j).2.1
    rw [hkl j] at hsp
    exact rvsEnd_hp_norm (A.h j) (A.hp j) (A.hop j) (hpk j) (hp1 j) hsp

/-- Infinite case: `rvsHS (hp) → ∞` and `‖hp‖ ≤ 1/4`. -/
theorem rvsEnd_inf_ops (A : rvsAsmSeq) (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
    (hφ100 : ∀ j, 100 ≤ φ j) (hkl : ∀ j, (A.k j : ℝ) + (A.l j : ℝ) = (φ j : ℝ))
    (hkφ : ∀ j, A.k j ≤ φ j)
    (T C c σ : ℝ) (hC : 0 ≤ C) (hc : 0 < c)
    (tt ℓ b x : ℕ → ℝ)
    (ht0 : ∀ j, 0 ≤ tt j) (hCT : ∀ j, C * tt j ≤ 1 / 9) (hcb : ∀ j, c * tt j ≤ b j)
    (hℓ1 : ∀ j, 1 ≤ ℓ j)
    (hH2 : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      |x j ^ 2 - 4 * ℓ j * b j| ≤ ε * (1 + tt j * ℓ j))
    (hlim : Tendsto (fun j => ((A.k j : ℝ) / (φ j : ℝ)) * Real.sqrt (ℓ j * b j)) atTop atTop)
    (hx0 : ∀ j, 0 ≤ x j) (hxsq : ∀ j, x j ^ 2 ≤ (1 / 20000) * Real.log (φ j))
    (d : ∀ j, RvsV (A.m j) →L[ℝ] RvsV (A.m j))
    (hd : ∀ j, (1 + d j) * (1 + A.h j) = 1)
    (hu : ∀ j, |Real.sqrt (rvsHS (d j)) - x j| ≤ 1 / (φ j : ℝ))
    (hnh : ∀ j, ‖A.h j‖ ≤ C * tt j + 1 / (φ j : ℝ)) :
    (∀ j, ‖A.hp j‖ ≤ 1 / 4) ∧ Tendsto (fun j => rvsHS (A.hp j)) atTop atTop := by
  have hφpos : ∀ j, (0 : ℝ) < φ j := fun j => by
    exact_mod_cast (show 0 < φ j from by have := hφ100 j; omega)
  have hpk : ∀ j, (0 : ℝ) ≤ (A.k j : ℝ) / (φ j : ℝ) := fun j =>
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hp1 : ∀ j, (A.k j : ℝ) / (φ j : ℝ) ≤ 1 := fun j =>
    (div_le_one (hφpos j)).mpr (by exact_mod_cast hkφ j)
  have hp0' : ∀ j, (0 : ℝ) < (A.k j : ℝ) / (φ j : ℝ) := fun j =>
    div_pos (by exact_mod_cast A.hk j) (hφpos j)
  have hb0 : ∀ j, 0 ≤ b j := fun j => le_trans (mul_nonneg hc.le (ht0 j)) (hcb j)
  have hPH := rvs_wir_num_inf (fun j => (A.k j : ℝ) / (φ j : ℝ)) ℓ b tt (fun j => x j ^ 2) c hc
    hp0' hp1 hℓ1 ht0 hcb hH2 hlim
  have hφR : Tendsto (fun j => (φ j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hφ
  have hδ : Tendsto (fun j => 1 / (φ j : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hφR
  have hδx : Tendsto (fun j => 1 / (φ j : ℝ) * x j) atTop (𝓝 0) :=
    rvsEnd_delta_x φ hφ (fun j => by have := hφ100 j; omega) x hx0 hxsq
  -- `p² D - p² x² → 0`
  have hdiff : ∀ j, |((A.k j : ℝ) / (φ j : ℝ)) ^ 2 * rvsHS (d j)
      - ((A.k j : ℝ) / (φ j : ℝ)) ^ 2 * x j ^ 2|
      ≤ 2 * (1 / (φ j : ℝ) * x j) + (1 / (φ j : ℝ)) * (1 / (φ j : ℝ)) := by
    intro j
    have hsq : Real.sqrt (rvsHS (d j)) ^ 2 = rvsHS (d j) := Real.sq_sqrt (rvsEnd_rvsHS_nonneg _)
    have hsd := rvsEnd_sq_diff (Real.sqrt (rvsHS (d j))) (x j) (1 / (φ j : ℝ))
      (Real.sqrt_nonneg _) (hx0 j) (by positivity) (hu j)
    rw [hsq] at hsd
    have hp2 : ((A.k j : ℝ) / (φ j : ℝ)) ^ 2 ≤ 1 := by
      nlinarith [hpk j, hp1 j]
    have hp2' : 0 ≤ ((A.k j : ℝ) / (φ j : ℝ)) ^ 2 := sq_nonneg _
    have e : ((A.k j : ℝ) / (φ j : ℝ)) ^ 2 * rvsHS (d j)
        - ((A.k j : ℝ) / (φ j : ℝ)) ^ 2 * x j ^ 2
        = ((A.k j : ℝ) / (φ j : ℝ)) ^ 2 * (rvsHS (d j) - x j ^ 2) := by ring
    rw [e, abs_mul, abs_of_nonneg hp2']
    have hb : |rvsHS (d j) - x j ^ 2| ≤ (1 / (φ j : ℝ)) * (2 * x j + 1 / (φ j : ℝ)) := hsd
    calc ((A.k j : ℝ) / (φ j : ℝ)) ^ 2 * |rvsHS (d j) - x j ^ 2|
        ≤ 1 * |rvsHS (d j) - x j ^ 2| := mul_le_mul_of_nonneg_right hp2 (abs_nonneg _)
      _ ≤ (1 / (φ j : ℝ)) * (2 * x j + 1 / (φ j : ℝ)) := by linarith
      _ = 2 * (1 / (φ j : ℝ) * x j) + (1 / (φ j : ℝ)) * (1 / (φ j : ℝ)) := by ring
  have hbound : Tendsto (fun j => 2 * (1 / (φ j : ℝ) * x j)
      + (1 / (φ j : ℝ)) * (1 / (φ j : ℝ))) atTop (𝓝 0) := by
    have := (hδx.const_mul 2).add (hδ.mul hδ)
    simpa using this
  have hdiff0 : Tendsto (fun j => ((A.k j : ℝ) / (φ j : ℝ)) ^ 2 * rvsHS (d j)
      - ((A.k j : ℝ) / (φ j : ℝ)) ^ 2 * x j ^ 2) atTop (𝓝 0) :=
    squeeze_zero_norm (fun j => by rw [Real.norm_eq_abs]; exact hdiff j) hbound
  have hPD : Tendsto (fun j => ((A.k j : ℝ) / (φ j : ℝ)) ^ 2 * rvsHS (d j)) atTop atTop := by
    have := hPH.atTop_add hdiff0
    refine this.congr (fun j => by ring)
  -- bounds on `h`
  have hph : ∀ j, (A.k j : ℝ) / (φ j : ℝ) * ‖A.h j‖ ≤ 1 / 9 + 1 / 100 := by
    intro j
    have hδj : 1 / (φ j : ℝ) ≤ 1 / 100 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hφ100 j)
    have h1 : ‖A.h j‖ ≤ 1 / 9 + 1 / 100 := le_trans (hnh j) (by linarith [hCT j, hδj])
    have hpn : (A.k j : ℝ) / (φ j : ℝ) ≤ 1 := hp1 j
    have hn0 : 0 ≤ ‖A.h j‖ := norm_nonneg _
    nlinarith [hpk j]
  refine ⟨fun j => ?_, ?_⟩
  · have hnp := rvsEnd_hp_norm (A.h j) (A.hp j) (A.hop j) (hpk j) (hp1 j)
      (by have hsp := (A.hp_spec j).2.1; rw [hkl j] at hsp; exact hsp)
    have h2 := hph j
    have h3 : ‖A.hp j‖ ≤ (8 / 7) * ((A.k j : ℝ) / (φ j : ℝ) * ‖A.h j‖) := by
      linarith [hnp]
    nlinarith
  · have hlow : ∀ j, (27 / 100 : ℝ) * (((A.k j : ℝ) / (φ j : ℝ)) ^ 2 * rvsHS (d j))
        ≤ rvsHS (A.hp j) := by
      intro j
      have hsp := (A.hp_spec j).2.1
      rw [hkl j] at hsp
      have hv := rvsAsm_hp_vs_D (A.h j) (A.hp j) (d j) (fun x y => (A.hsym j x y).symm) (A.hop j)
        _ (hpk j) (hp1 j) hsp (hd j)
      have hPDnn : 0 ≤ ((A.k j : ℝ) / (φ j : ℝ)) ^ 2 * rvsHS (d j) :=
        mul_nonneg (sq_nonneg _) (rvsEnd_rvsHS_nonneg _)
      have hpn := hph j
      have hfac : 6 * ((A.k j : ℝ) / (φ j : ℝ)) * ‖A.h j‖ ≤ 6 * (1 / 9 + 1 / 100) := by
        nlinarith
      have hQP := mul_le_mul_of_nonneg_right hfac hPDnn
      have habs := (abs_le.mp hv).1
      nlinarith [hPDnn]
    exact tendsto_atTop_mono hlow (Tendsto.const_mul_atTop (by norm_num) hPD)

end RieszChaos.ProofsB
