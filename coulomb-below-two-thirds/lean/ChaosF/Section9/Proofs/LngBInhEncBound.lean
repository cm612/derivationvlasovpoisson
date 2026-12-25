module

public import ChaosF.Section9.Proofs.LngBInhSparse
public import ChaosF.Section9.Proofs.LngBInhEncCount
public import ChaosF.Section3.Proofs.EncCount

/-! # Part F, Section 9: the power saving for encounter entries (L10204–10272) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc eW)
open S9 Set

theorem lngB_inh_enc_bound (hfixed : Work.FixedUnif) (ζ : ℝ → ℝ) (hζ : Cutoff ζ)
    (T pad Cf cf : ℝ) (r : RunConst) (hr : r.Pos) :
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ P : Pm, P.Big m₁ κ₀ ∅ → ∀ Cs : ℝ, 0 < Cs →
      ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
        ∀ (R : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ) (D : Block N),
          Over pad Cf cf r E R Z te g D → Ready P D T pad Cf cf E.f →
          ∀ H : Entries N, IsHistory D H → ∀ n t, Prefix D H Cs n t →
            ((enteredBy D H (ByEncounter D H) n).card : ℝ) ≤ (N : ℝ) ^ (-c) * D.k := by
  obtain ⟨ms, κs, hκs, hs⟩ := lngB_inh_sparse hfixed ζ hζ T pad Cf cf r hr 1
  obtain ⟨mf, κf, hκf, hf⟩ := lngB_inh_free ζ hζ T pad Cf cf
  refine ⟨max ms mf, min κs κf, lt_min hκs hκf, ?_⟩
  intro P hP Cs hCs
  obtain ⟨cs, hcs, Ns, hNs⟩ := hs P (lngB_inh_big hP (le_max_left _ _) (min_le_left _ _)) Cs hCs
  obtain ⟨Nf, hNf⟩ := hf P (lngB_inh_big hP (le_max_right _ _) (min_le_right _ _))
  obtain ⟨ca, _hca, ma, Na, hNa⟩ := long_params_proof P.CR hP.pos.2.1
  obtain ⟨L, L2, hL0, hL, hL20, hL2⟩ := ec_smooth_bounds_gen ec_theta_contDiff ec_theta_compact
  obtain ⟨Nr, hNr⟩ := lp_absorb 2 (eW - xr) (by norm_num [eW, xr, eta])
  let a := min cs (1 / 20)
  let K := (P.m₀ : ℝ) * (48 * (L2 + 2 * L) + 2 * L * Cs)
  have ha : 0 < a := lt_min hcs (by norm_num)
  obtain ⟨Nk, hNk⟩ := lp_absorb K (a / 2) (half_pos ha)
  refine ⟨a / 2, half_pos ha, Ns + Nf + Na + Nr + Nk + 4, ?_⟩
  intro E hζE hTE N hN' hN R Z te g D hov hD H hh n t hp
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn : (0 : ℝ) < N := zero_lt_one.trans_le hn1
  have hk : 0 ≤ D.k := (Real.rpow_nonneg hn.le _).trans hD.k_low
  have hζD : D.ζ = ζ := by rw [hov.eq]; exact hζE
  have ha' := (hNa N (by omega) hN D hD.physical.beta hD.k_low hD.k_up).1
  have hfree := hNf E.f N (by omega) hN D hζD hD H hh
  have hlog := ec_logScale_two (N := N) (by omega)
  have hL3 : 3 ≤ logScale N ^ 2 := by nlinarith
  let ρ := logScale N ^ 1 * (par D).Rflat N
  have hflat : sc eW N ≤ (par D).Rflat N := by
    change sc eW N ≤ (N : ℝ) ^ (-(6 * eta) / 4) * ((N : ℝ) ^ (6 * eta) * sc eW N)
    rw [← mul_assoc, ← Real.rpow_add hn]
    exact le_mul_of_one_le_left (Real.rpow_nonneg hn.le _)
      (Real.one_le_rpow hn1 (by norm_num [eta]))
  have hρ : 2 * sc xr N ≤ ρ := by
    calc
      _ ≤ sc (eW - xr) N * sc xr N :=
        mul_le_mul_of_nonneg_right (hNr N (by omega)) (Real.rpow_nonneg hn.le _)
      _ = sc eW N := by unfold sc; rw [← Real.rpow_add hn, sub_add_cancel]
      _ ≤ (par D).Rflat N := hflat
      _ ≤ ρ := le_mul_of_one_le_left ((Real.rpow_nonneg hn.le _).trans hflat)
        (by simpa only [pow_one] using (show 1 ≤ logScale N by linarith))
  have hcount := lngB_inh_enc_count hL0 hL20 hL hL2 hh hD.physical hN hfree ha' hL3 hρ hp
  have hs' := hNs E hζE hTE N (by omega) hN R Z te g D hov hD H hh n t hp
  have hsp : Sparse.sparseSum D.ζ (par D) (before D H n) (entry D H) D.γ t ρ ≤
      (N : ℝ) ^ (-a) * D.k := by
    refine hs'.trans (mul_le_mul_of_nonneg_right ?_ hk)
    exact Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg (min_le_left _ _))
  have hW : 0 < sc xr N := Real.rpow_pos_of_pos hn _
  have hext : 2 * L / sc xr N * extB D H t ≤ (2 * L * Cs) * ((N : ℝ) ^ (-a) * D.k) := by
    calc
      _ ≤ 2 * L / sc xr N * (Cs * (D.k * sc xT N)) :=
        mul_le_mul_of_nonneg_left hp.2.2 (by positivity)
      _ = (2 * L * Cs) * ((sc xT N / sc xr N) * D.k) := by ring
      _ ≤ _ := by
        have hscale : sc xT N / sc xr N ≤ (N : ℝ) ^ (-a) := by
          unfold sc
          rw [← Real.rpow_sub hn]
          exact Real.rpow_le_rpow_of_exponent_le hn1
            (by norm_num [xT, xr, eta]; linarith [min_le_right cs (1 / 20 : ℝ)])
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hscale hk) (by positivity)
  have hbound := hcount.trans (add_le_add (mul_le_mul_of_nonneg_left hsp (by positivity)) hext)
  have hpow : (N : ℝ) ^ (-a) = (N : ℝ) ^ (-(a / 2)) * (N : ℝ) ^ (-(a / 2)) := by
    rw [← Real.rpow_add hn]
    congr 1
    ring
  have hK : K * (N : ℝ) ^ (-(a / 2)) ≤ 1 := by
    calc
      _ ≤ (N : ℝ) ^ (a / 2) * (N : ℝ) ^ (-(a / 2)) :=
        mul_le_mul_of_nonneg_right (hNk N (by omega)) (Real.rpow_nonneg hn.le _)
      _ = _ := by rw [← Real.rpow_add hn, add_neg_cancel, Real.rpow_zero]
  refine (lngB_inh_encounter_card hh hD.launch.size n).trans ?_
  calc
    _ ≤ P.m₀ * (48 * (L2 + 2 * L) * ((N : ℝ) ^ (-a) * D.k) +
        2 * L * Cs * ((N : ℝ) ^ (-a) * D.k)) :=
      mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _)
    _ = (K * (N : ℝ) ^ (-(a / 2))) * ((N : ℝ) ^ (-(a / 2)) * D.k) := by
      rw [hpow]
      dsimp only [K]
      ring
    _ ≤ _ := by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hK (mul_nonneg (Real.rpow_nonneg hn.le _) hk)

end ChaosF.Proofs
