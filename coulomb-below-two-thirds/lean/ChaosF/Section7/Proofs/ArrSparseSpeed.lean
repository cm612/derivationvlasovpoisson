module

public import ChaosF.Section7.Proofs.ArrVisitIncidence
public import ChaosF.Section7.Proofs.ArrTubeSetup

/-! # Speed and incidence bounds for the sparse tube count -/

@[expose] public section

namespace ChaosF.Proofs

open Set Finset S6 S7 Classical

theorem arr_sparse_speed (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
    ∃ n : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), n ≤ N → F.Setup s P Bs T pad Cf cf N →
      ∀ (Z : Config N) (i k : Fin N), ‖(Z i).2‖ ≤ logScale N^2 →
        ‖(Z k).2‖ ≤ logScale N^2 → ∀ t ∈ Icc F.α F.θ,
          ‖(F.rel s Z i k t).2‖ ≤ 8 * logScale N^2 := by
  obtain ⟨n, hsetup⟩ := arr_window_setup P Bs T pad Cf cf
  refine ⟨n, ?_⟩
  intro F N s hn h Z i k hi hk t ht
  have hwin := hsetup N hn F s h
  have hs : s ∈ paddedWindow F.E.T pad := by
    have hpad := hwin.env.data.pad_pos
    have hs' := hwin.in_time hwin.time
    exact ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
  have hvel := cap_rel_vel_bound s Z P Bs T pad Cf cf h i k
  have hvs := hvel s h.mem
  change ‖(F.E.φ s s (Z i) - F.E.φ s s (Z k)).2 - (F.rel s Z i k F.α).2‖ ≤ _ at hvs
  rw [h.env.flow.self s hs, h.env.flow.self s hs, Prod.snd_sub] at hvs
  have ht' := hvel t ht
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hsm : 2 * Cf * scTau N ≤ 1 := by linarith [hwin.small]
  have hL := one_le_pow₀ (n := 2) (st_logScale_one h.two)
  calc
    _ ≤ ‖(F.rel s Z i k F.α).2‖ + ‖(F.rel s Z i k t).2 - (F.rel s Z i k F.α).2‖ := by
      have hh := norm_sub_le_norm_sub_add_norm_sub (F.rel s Z i k t).2 (F.rel s Z i k F.α).2 0
      simpa only [sub_zero, add_comm] using hh
    _ ≤ ‖(Z i).2 - (Z k).2‖ + 2 := by
      have hh := norm_sub_le_norm_sub_add_norm_sub (F.rel s Z i k F.α).2 ((Z i).2 - (Z k).2) 0
      rw [sub_zero, sub_zero, norm_sub_rev (F.rel s Z i k F.α).2 ((Z i).2 - (Z k).2)] at hh
      linarith only [hh, hsm, hvs, ht']
    _ ≤ _ := by linarith only [norm_sub_le (Z i).2 (Z k).2, hi, hk, hL]

theorem arr_sparse_incidence {N : ℕ} (F : Pred) (L : Restart N) (b : Bool)
    (Z : Config N) (S' S : Finset (Fin N)) (κ Λ z : ℝ) (hs : S ⊆ S')
    (hc : F.Coarse (L.I.from' b) Z 20 Λ S') (hΛ : 0 ≤ Λ)
    (hf : ∀ i ∈ S, ∀ j ∈ S, Fine F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j →
      (F.cgraph (L.I.from' b) Z 20).Adj i j)
    (hspd : ∀ i ∈ S, ∀ j ∈ S, spd F L b Z i j ≤ 4 * logScale N^2) (i : Fin N) :
    ((Finset.univ.filter fun e : Fin N × Fin N => e.1 ∈ S ∧ e.2 ∈ S ∧
      Fine F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') e.1 e.2 ∧
      (e.1 = i ∨ e.2 = i)).card : ℝ) ≤ 2 * Λ := by
  classical
  let U := 2 * logScale N^2
  let P : Finset (Fin N × Fin N) := (S ×ˢ S).filter fun e =>
    Fine F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') e.1 e.2 ∧ spd F L b Z e.1 e.2 ≤ 2*U
  let A := Finset.univ.filter fun e : Fin N × Fin N => e.1 ∈ S ∧ e.2 ∈ S ∧
    Fine F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') e.1 e.2 ∧ (e.1 = i ∨ e.2 = i)
  have hsub : A ⊆ P.filter (fun e => e.1 = i ∨ e.2 = i) := by
    intro e he
    obtain ⟨_, h₁, h₂, hF, hE⟩ := mem_filter.mp he
    have hp : spd F L b Z e.1 e.2 ≤ 2*U := by unfold U; linarith [hspd _ h₁ _ h₂]
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h₁,h₂⟩, hF, hp⟩, hE⟩
  have hi := arr_visit_incidence F L b Z S' S κ Λ z U hs hc hf i
  have hcard : A.card ≤ 2 * ⌊Λ⌋₊ := (Finset.card_le_card hsub).trans hi
  have hcard' : (A.card : ℝ) ≤ 2 * (⌊Λ⌋₊ : ℝ) := by exact_mod_cast hcard
  exact hcard'.trans (mul_le_mul_of_nonneg_left (Nat.floor_le hΛ) (by norm_num))

end ChaosF.Proofs
