module

public import ChaosF.Section9.Proofs.LongParams
public import ChaosF.Section3.Proofs.RegBasicRef

/-! # Part F, Section 9: velocity variation of regular labels of an old block (L10182–10204) -/

@[expose] public section

namespace ChaosF.Proofs

open S3
open S9 (xr lp_absorb)
open Set

theorem lngB_ext_velocity (T pad Cf cf : ℝ) (hp : 0 < pad) (hc : 0 < Cf) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ f, ChaosData T pad Cf cf f →
      ∀ D : Block N, D.Physical T pad f → ∀ H : Entries N, H.IsHistory D →
      ∀ (C c : ℝ) (m : ℕ), H.RegularBounds D f C c m →
      ∀ i ∉ H.before D H.len, ∀ u ∈ Icc 0 D.tf,
        ‖(D.γ u i).2 - (D.γ 0 i).2‖ ≤ sc xr N / 8 := by
  obtain ⟨Np, hp'⟩ := lp_absorb (4 / pad) (-eH) (by norm_num [eH, eta])
  obtain ⟨Nv, hv'⟩ := lp_absorb (8 * (4 + 2 * Cf)) (xr - eds) (by norm_num [xr, eds, eta])
  refine ⟨max Np Nv, ?_⟩
  intro N hlarge hN f hf D hD H _ C c m hreg i hi u hu
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn : (0 : ℝ) < N := zero_lt_one.trans_le hn1
  have hH : 0 < sc eH N := Real.rpow_pos_of_pos hn _
  have hpad' : 4 * sc eH N ≤ pad := by
    have hp'' := (div_le_iff₀ hp).mp (hp' N ((le_max_left _ _).trans hlarge))
    rw [Real.rpow_neg hn.le, ← div_eq_inv_mul] at hp''
    exact (le_div_iff₀ hH).mp hp''
  have hpad : D.tf < pad := by linarith [hD.range.2]
  have hcur : i ∉ H.cur D u := by
    intro h
    apply hi
    simp only [Entries.cur, Entries.before, min_self, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_filter, Finset.mem_range] at h ⊢
    rcases h with h | ⟨k, hk, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨k, hk.1, h⟩
  have hent := ((rg_notmem_cur_iff D H i hu.2).mp hcur).2.le
  have htrack := hreg.velocity u hu i hent
  have href := rg_bar_vel_change D hD hpad hf i hu
  rw [rg_bar_zero D hD hpad i] at href
  have hguard : S3.guard N (D.kind i) ≤ 4 * sc eds N := by
    cases hk : D.kind i
    · exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eD, EStar, ed0, eP, eds, eta])) (by norm_num)
    · exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eD, aStar, ed0, eP, eds, eta])) (by norm_num)
    · change sc eds N ≤ 4 * sc eds N
      have h₀ : 0 ≤ sc eds N := Real.rpow_nonneg hn.le _
      linarith
  have htime : u ≤ 2 * sc eds N := hu.2.trans (hD.range.2.trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eH, eds, eta])) (by norm_num)))
  have hv : 8 * (4 + 2 * Cf) * sc eds N ≤ sc xr N := by
    calc
      _ ≤ sc (xr - eds) N * sc eds N :=
        mul_le_mul_of_nonneg_right (hv' N ((le_max_right _ _).trans hlarge)) (Real.rpow_nonneg hn.le _)
      _ = _ := by unfold sc; rw [← Real.rpow_add hn, sub_add_cancel]
  calc
    _ ≤ ‖(D.γ u i).2 - (D.bar u i).2‖ + ‖(D.bar u i).2 - (D.γ 0 i).2‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 4 * sc eds N + Cf * (2 * sc eds N) :=
      add_le_add (htrack.trans hguard) (href.trans (mul_le_mul_of_nonneg_left htime hc.le))
    _ = (8 * (4 + 2 * Cf) * sc eds N) / 8 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hv (by norm_num)

#print axioms lngB_ext_velocity

end ChaosF.Proofs
