module

public import ChaosF.Section9.Proofs.LngBInhFree
public import ChaosF.Section9.Proofs.LngAVisitOne
public import ChaosF.Section9.Proofs.LngCShellBox

/-! Track actual targets of shell contacts up to entry and turn those contacts into tube hits. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries VisitTest sc)
open S9 Set Classical

/-- A target before entry tracks its reference velocity at every shell speed. -/
theorem lngC_shell_targets (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) :
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ P : Pm, P.Big m₁ κ₀ ∅ →
      ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N →
        ∀ D : Block N, D.ζ = ζ → Ready P D T pad Cf cf f → ∀ H : Entries N, IsHistory D H →
          ∀ u ∈ Icc 0 D.tf, ∀ j, u ≤ entry D H j →
            ∀ U : ℝ, sc xr N / 4 ≤ U → ‖(D.γ u j).2 - (D.bar u j).2‖ ≤ U := by
  obtain ⟨m, κ, hκ, hfree⟩ := lngB_inh_free ζ hζ T pad Cf cf
  refine ⟨m, κ, hκ, fun P hP => ?_⟩
  by_cases hdata : 0 < pad ∧ 0 < Cf
  swap
  · exact ⟨0, fun _ _ _ _ _ _ hR => (hdata ⟨hR.data.pad_pos, hR.data.C_pos⟩).elim⟩
  obtain ⟨Nf, hf⟩ := hfree P hP
  obtain ⟨Np, hp⟩ := lngA_one_threshold (Cf := Cf) hdata.1
  obtain ⟨Nv, hv⟩ := lp_absorb (16 * Cf) (xr - xT) (by norm_num [xr, xT, eta])
  refine ⟨Nf + Np + Nv, ?_⟩
  intro f N hlarge hN D hζD hR H hh u hu j he U hU
  have hN₂ : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  obtain ⟨_, _, _, hsmall, _⟩ := hp N (by omega) hN
  have hX : 0 < sc xT N := lp_sc_pos hN₂ _
  have hpad : D.tf < pad := hR.physical.range.2.trans_lt (by linarith)
  have hfree := hf f N (by omega) hN D hζD hR H hh u hu j he
  have hvel : ‖(D.γ u j).2 - (D.γ 0 j).2‖ ≤ sc xr N / 100 :=
    (norm_snd_le (Sparse.mark (sc xT N) 0 u (D.γ u j) -
      Sparse.mark (sc xT N) 0 0 (D.γ 0 j))).trans hfree
  have href := lngB_bar_vel_change D hR.physical hpad hR.data j hu
  rw [lngB_bar_zero D hR.physical hpad j] at href
  have htime : u ≤ 2 * sc xT N := hu.2.trans hR.physical.range.2
  have hvsmall : Cf * (2 * sc xT N) ≤ sc xr N / 8 := by
    have h := mul_le_mul_of_nonneg_right (hv N (by omega)) hX.le
    change 16 * Cf * sc xT N ≤ (N : ℝ) ^ (xr - xT) * (N : ℝ) ^ xT at h
    rw [← Real.rpow_add hNpos, sub_add_cancel] at h
    change 16 * Cf * sc xT N ≤ sc xr N at h
    linarith
  have htri := norm_sub_le_norm_sub_add_norm_sub (D.γ u j).2 (D.γ 0 j).2 (D.bar u j).2
  rw [norm_sub_rev (D.γ 0 j).2 (D.bar u j).2] at htri
  exact htri.trans ((add_le_add hvel (href.trans
    ((mul_le_mul_of_nonneg_left htime hdata.2.le).trans hvsmall))).trans (by
      linarith [show 0 ≤ sc xr N from (lp_sc_pos hN₂ _).le]))

/-- The cutoff fits the prescribed width in either shell range, with a uniform power margin. -/
lemma lngC_shell_cutoff : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ z U : ℝ, z ≤ 261 / 1000 + xD → sc xr N / 4 ≤ U → sc xb N ≤ lngC_width N z U := by
  obtain ⟨N₀, hN₀⟩ := lngC_radius
  refine ⟨N₀, fun N hlarge hN z U hz hU => ?_⟩
  have hN₂ : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h₁ : 1 ≤ sc (1 / 50) N := Real.one_le_rpow (by linarith) (by norm_num)
  have hcut := le_mul_of_one_le_left (lp_sc_pos hN₂ xb).le h₁
  obtain ⟨hfast, hslow⟩ := hN₀ N hlarge hN z U hz hU
  unfold lngC_width
  split_ifs
  · exact hcut.trans hfast
  · exact hcut.trans hslow

/-- A source in a transported box produces a shell tube hit for every target before entry. -/
theorem lngC_shell_box_hit (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (z₀ : ℝ) :
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ P : Pm, P.Big m₁ κ₀ ∅ →
      ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N →
        ∀ D : Block N, D.ζ = ζ → Ready P D T pad Cf cf f → ∀ H : Entries N, IsHistory D H →
          ∀ z ∈ Icc z₀ (261 / 1000 + xD), ∀ U : ℝ, sc xr N / 4 ≤ U →
            ∀ a : ℝ, 0 ≤ a → a ≤ 1 → a + lngC_slabLen N z U ≤ 3 * sc xT N →
              ∀ x v : Pos, ‖x‖ ≤ (N : ℝ) ^ 6 → ‖v‖ ≤ (N : ℝ) ^ 6 →
                ∃ τ : VisitTest, lngC_ShellTubeOk (N := N) P z U m₁ τ ∧ τ.start = a ∧
                  τ.path = (fun u => (x + (u - a) • v, v)) ∧
                  ∀ i l u, u ∈ Icc a (a + lngC_slabLen N z U) → u ∈ Icc 0 D.tf →
                    u ≤ entry D H i → lngC_ShellContact D U u l i →
                    ‖(D.γ u l).1 - (x + (u - a) • v)‖ ≤ lngC_width N z U →
                    ‖(D.γ u l).2 - v‖ ≤ U → lngC_ShellTubeHit P D U i τ u := by
  obtain ⟨m, κ, hκ, htrack⟩ := lngC_shell_targets ζ hζ T pad Cf cf
  obtain ⟨Nc, hc⟩ := lngC_shell_cutoff
  refine ⟨max m 7, κ, hκ, fun P hP => ?_⟩
  have hPm : P.Big m κ ∅ := ⟨(le_max_left _ _).trans hP.m, hP.κ, hP.𝒵, hP.pos⟩
  obtain ⟨Nt, ht⟩ := htrack P hPm
  obtain ⟨Nv, hv⟩ := lp_absorb 8 (P.κ / 20) (by linarith [hP.κ.1])
  refine ⟨Nc + Nt + Nv, ?_⟩
  intro f N hlarge hN D hζD hR H hh z hz U hU a ha ha₁ hslab x v hx hv₀
  have hN₂ : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hUpos : 0 < U := (div_pos (lp_sc_pos hN₂ _) (by norm_num : (0 : ℝ) < 4)).trans_le hU
  have hLv : 8 ≤ P.Lv N := hv N (by omega)
  obtain ⟨τ, hok, hstart, hpath, hhit⟩ := lngC_shell_box_contact hN P D z U a (max m 7)
    (le_max_right _ _) x v hx hv₀ ha ha₁ hslab hUpos hLv (hc N (by omega) hN z U hz.2 hU)
  refine ⟨τ, hok, hstart, hpath, ?_⟩
  intro i l u hu huD hi hcontact hpos hvel
  exact hhit i l u hu hcontact hpos hvel (ht f N (by omega) hN D hζD hR H hh u huD i hi U hU)

end ChaosF.Proofs
