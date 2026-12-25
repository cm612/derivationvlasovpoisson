module

public import ChaosF.Section9.Proofs.LngBInhWork
public import ChaosF.Section9.Proofs.LngBInhFree
public import ChaosF.Section3.Proofs.VelC5
public import ChaosF.Section3.WorkUnif

/-! # Part F, Section 9: the long-prefix bound on separated velocity centres (L10204–10272) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc eW)
open S9 Set MeasureTheory Classical

theorem lngB_inh_vel_claim (hB : Work.ScoreBumpsUnif) (ζ : ℝ → ℝ) (hζ : Cutoff ζ)
    (T pad Cf cf : ℝ) (r : RunConst) (hr : r.Pos) (c₁ : ℝ) (hc₁ : 0 < c₁) :
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ P : Pm, P.Big m₁ κ₀ ∅ → ∀ Cs : ℝ, 0 < Cs →
      ∃ c₂ : ℝ, 0 < c₂ ∧ ∃ N₀ : ℕ, ∀ E : Env, E.ζ = ζ → E.T = T →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (R' : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ) (D : Block N),
        Over pad Cf cf r E R' Z te g D → Ready P D T pad Cf cf E.f →
        ∀ H : Entries N, IsHistory D H → ∀ n t, Prefix D H Cs n t →
        ∀ R : ℝ, (N : ℝ) ^ c₁ * sc eW N ≤ R → R ≤ (N : ℝ) ^ (-c₁) →
        ∀ (n' : ℕ) (c : Fin n' → Phase) (τ : Fin n' → ℝ) (i : Fin n' → Fin N), (n' : ℝ) ≤ D.k →
          (∀ α, τ α ∈ Icc 0 t) → (∀ α, i α ∈ before D H n ∧ entry D H (i α) ≤ τ α) →
          (∀ α, (c α).2 = (D.γ (τ α) (i α)).2) →
          (∀ α, ∀ l ∈ before D H n, entry D H l ≤ τ α → 100 * R < ‖(c α).2 - (D.γ 0 l).2‖) →
          (∀ α β, α ≠ β → 100 * R ≤ ‖(c α).2 - (c β).2‖) → (n' : ℝ) ≤ (N : ℝ) ^ (-c₂) * D.k := by
  obtain ⟨md, κd, hκd, hdata⟩ := lngB_inh_work_data ζ hζ T pad Cf cf r hr
  obtain ⟨mf, κf, hκf, hfree⟩ := lngB_inh_free ζ hζ T pad Cf cf
  refine ⟨max md mf, min κd κf, lt_min hκd hκf, ?_⟩
  intro P hP Cs hCs
  obtain ⟨C₀, hC₀, N₁, hDat⟩ := hdata P (lngB_inh_big hP (le_max_left _ _) (min_le_left _ _)) Cs hCs
  obtain ⟨Nf, hNf⟩ := hfree P (lngB_inh_big hP (le_max_right _ _) (min_le_right _ _))
  obtain ⟨C, hCpos, N₂, hBh⟩ := hB Cf T pad Cf cf (1 / 10000) C₀ (1 / 40000)
    (by norm_num [sigmaStar, eta]) hC₀ (by norm_num [sigmaStar, eta]) 3 vlc_psi
    vlc_psi_contDiff (fun _ hx => vlc_psi_one hx) (fun _ hx => vlc_psi_zero hx) vlc_psi_range
  obtain ⟨L, hL0, hLb⟩ := vlc_grad_bound
  let m := min (1 / 40000 : ℝ) c₁
  have hmpos : 0 < m := lt_min (by norm_num) hc₁
  have hmle1 : m ≤ 1 / 40000 := min_le_left _ _
  have hmle2 : m ≤ c₁ := min_le_right _ _
  obtain ⟨N₃, hN₃⟩ := lp_absorb (2 * C + L * C₀) (m / 2) (half_pos hmpos)
  refine ⟨m / 2, half_pos hmpos, N₁ + N₂ + N₃ + Nf, ?_⟩
  intro E hζE hTE N hN hN2 R' Z te g D hov hR' H hH n t hP R hR1 hR2 n' c τ i hk hτ hi hc hfar hsep
  have hNx : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hNpos : (0 : ℝ) < N := by linarith
  have hPhys := hR'.physical
  have hζD : D.ζ = ζ := by rw [hov.eq]; exact hζE
  have hcb : CutoffBound Cf D.ζ := by rw [hζD, ← hζE]; exact hov.good.core
  obtain ⟨hBd, _⟩ := hDat E hζE hTE N (by omega) hN2 R' Z te g D hov hR' H hH n t hP
  have ht0 : 0 ≤ t := hP.1.2.1
  have htf : t ≤ D.tf := hP.1.2.2.1
  have hεpos : 0 < D.ε := Real.rpow_pos_of_pos hNpos _
  have hWpos : 0 < sc eW N := Real.rpow_pos_of_pos hNpos _
  have hWle1 : sc eW N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hNx (by norm_num [eW, eta])
  have hTh : (N : ℝ) ^ (1 / 2 : ℝ) * (D.ε / sc eW N) ≤ 1 := by
    unfold Block.ε coreRadius sc
    rw [← Real.rpow_sub hNpos, ← Real.rpow_add hNpos]
    exact Real.rpow_le_one_of_one_le_of_nonpos hNx (by norm_num [eW, eta]; linarith [hPhys.beta.1])
  obtain ⟨_, hZ⟩ := hBh D.ζ hPhys.cut hcb N (by omega) hN2 (lngB_inh_par D) (before D H n)
    (entry D H) D.γ t hBd hWle1 hTh
  -- the radius
  have hc1 : (1 : ℝ) ≤ (N : ℝ) ^ c₁ := Real.one_le_rpow hNx hc₁.le
  have hsc_le_R : sc eW N ≤ R := le_trans (le_mul_of_one_le_left hWpos.le hc1) hR1
  have hRpos : 0 < R := lt_of_lt_of_le hWpos hsc_le_R
  have hR_le1 : R ≤ 1 := hR2.trans (Real.rpow_le_one_of_one_le_of_nonpos hNx (by linarith))
  have hWR_eWr : sc xr N ≤ R := by
    have h1 : sc xr N ≤ sc eW N := by
      unfold sc; exact Real.rpow_le_rpow_of_exponent_le hNx (by unfold xr eW eta; norm_num)
    linarith
  -- the family
  obtain ⟨I', hI'⟩ : ∃ I' : Finset (Fin N), I' = (before D H n).filter (fun j => entry D H j ≤ t) :=
    ⟨_, rfl⟩
  have hI'mem : ∀ j ∈ I', j ∈ before D H n ∧ entry D H j ≤ t := by
    intro j hj; rw [hI', Finset.mem_filter] at hj; exact hj
  have hIeq : ∀ u ∈ Icc 0 t, Sparse.members I' (entry D H) u = Sparse.members (before D H n) (entry D H) u := by
    intro u hu; rw [hI']; exact vc5_members_eq _ _ hu.2
  have he : ∀ j ∈ I', 0 ≤ entry D H j ∧ entry D H j ≤ t := fun j hj =>
    ⟨lngA_entry_nonneg D hPhys.range.1 H (fun k hk => hH.range k hk) j, (hI'mem j hj).2⟩
  have hi' : ∀ α, i α ∈ I' ∧ entry D H (i α) ≤ τ α := fun α => by
    refine ⟨?_, (hi α).2⟩
    rw [hI', Finset.mem_filter]
    exact ⟨(hi α).1, (hi α).2.trans (hτ α).2⟩
  have h0 : ∀ j ∈ I', ∀ α, entry D H j ≤ τ α →
      vlc_psi (R⁻¹ • ((D.γ (entry D H j) j).2 - (c α).2)) = 0 := by
    intro j hj α hle
    obtain ⟨hjb, hjt⟩ := hI'mem j hj
    have hmem : entry D H j ∈ Icc 0 D.tf := ⟨(he j hj).1, hjt.trans htf⟩
    have hl' := hNf E.f N (by omega) hN2 D hζD hR' H hH _ hmem j le_rfl
    have hl : ‖(D.γ (entry D H j) j).2 - (D.γ 0 j).2‖ ≤ sc xr N / 100 :=
      (norm_snd_le _).trans hl'
    have hfa := hfar α j hjb hle
    have tri : (c α).2 - (D.γ 0 j).2 =
        ((c α).2 - (D.γ (entry D H j) j).2) + ((D.γ (entry D H j) j).2 - (D.γ 0 j).2) := by abel
    have hn : ‖(c α).2 - (D.γ 0 j).2‖ ≤ ‖(c α).2 - (D.γ (entry D H j) j).2‖ +
        ‖(D.γ (entry D H j) j).2 - (D.γ 0 j).2‖ := by
      have := norm_add_le ((c α).2 - (D.γ (entry D H j) j).2) ((D.γ (entry D H j) j).2 - (D.γ 0 j).2)
      rwa [← tri] at this
    have hq : 10 * R ≤ ‖(c α).2 - (D.γ (entry D H j) j).2‖ := by linarith
    apply vlc_far_zero hRpos
    rw [norm_sub_rev]; exact hq
  have hv (j : Fin N) (u : ℝ) (hu : u ∈ Icc 0 t) :
      HasDerivWithinAt (fun s => (D.γ s j).2) (vlcA D.ζ D.ε D.γ j u) (Icc 0 t) u := by
    have h := hPhys.system.velocity j (Finset.mem_univ _) u (Icc_subset_Icc_right htf hu)
    simpa only [vlcA, add_zero] using h.mono (Icc_subset_Icc_right htf)
  have hcont (i j : Fin N) :
      ContinuousOn (fun u => coreForce D.ζ D.ε ((D.γ u i).1 - (D.γ u j).1)) (Icc 0 t) := by
    by_cases h : i = j
    · subst j
      simp only [sub_self]
      exact continuousOn_const
    · exact (lngB_force_cont D hPhys hN2 i j h).mono (Icc_subset_Icc_right htf)
  have hfam := vlc_family_le (lngB_inh_par D) D.ζ D.γ ht0 hRpos
    hL0 hLb I' (entry D H) he (fun j _ u hu => hv j u hu) hcont c τ i hτ hi' hc h0 hsep
  rw [vc5_ZB_eq D.ζ _ I' (before D H n) (entry D H) D.γ ht0 hIeq] at hfam
  rw [vc5_ext_eq D.ζ _ I' (before D H n) (entry D H) D.γ ht0 hIeq] at hfam
  have hextB := hBd.exteriorB
  have hk0 : 0 ≤ D.k := by linarith [hBd.pos.2.2.1]
  -- the gain
  have hs0 : 0 ≤ Real.sqrt (charge N / D.ε) := Real.sqrt_nonneg _
  have hs2 : (Real.sqrt (charge N / D.ε)) ^ 2 = charge N / D.ε :=
    Real.sq_sqrt (div_nonneg (sv_charge_nonneg N) hεpos.le)
  have hy2 : ((N : ℝ) ^ (-(1 / 20000 : ℝ))) ^ 2 = (N : ℝ) ^ (-(1 / 10000 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
  have hy1 : (N : ℝ) ^ (-(1 / 20000 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hNx (by norm_num)
  have hy0 : 0 ≤ (N : ℝ) ^ (-(1 / 20000 : ℝ)) := Real.rpow_nonneg hNpos.le _
  have hsm : D.k * (Real.sqrt (charge N / D.ε) ^ 2 / sc eW N ^ 2) ≤ ((N : ℝ) ^ (-(1 / 20000 : ℝ))) ^ 2 := by
    rw [hs2, hy2]; exact hBd.small
  have hgain : Work.gain (lngB_inh_par D) N / R ^ 2 ≤
      2 * D.k * (N : ℝ) ^ (-(1 / 20000 : ℝ)) := by
    unfold Work.gain Work.s
    exact vc5_gain hBd.pos.2.2.1 hWpos hsc_le_R hs0 hy0 hy1 hsm
  have hab : (N : ℝ) ^ (1 / 40000 : ℝ) * (N : ℝ) ^ (-(1 / 20000 : ℝ)) = (N : ℝ) ^ (-(1 / 40000 : ℝ)) := by
    rw [← Real.rpow_add hNpos]; norm_num
  have hbd2 : C * (N : ℝ) ^ (1 / 40000 : ℝ) * Work.gain (lngB_inh_par D) N / R ^ 2
      ≤ 2 * C * D.k * (N : ℝ) ^ (-(1 / 40000 : ℝ)) := by
    rw [mul_div_assoc]
    calc _ ≤ C * (N : ℝ) ^ (1 / 40000 : ℝ) * (2 * D.k * (N : ℝ) ^ (-(1 / 20000 : ℝ))) :=
          mul_le_mul_of_nonneg_left hgain (mul_nonneg hCpos.le (Real.rpow_nonneg hNpos.le _))
      _ = 2 * C * D.k * (N : ℝ) ^ (-(1 / 40000 : ℝ)) := by
          rw [show C * (N : ℝ) ^ (1 / 40000 : ℝ) * (2 * D.k * (N : ℝ) ^ (-(1 / 20000 : ℝ))) =
            2 * C * D.k * ((N : ℝ) ^ (1 / 40000 : ℝ) * (N : ℝ) ^ (-(1 / 20000 : ℝ))) by ring, hab]
  -- the bound on the internal work
  have hbd := (hZ n' c τ hk hτ).2 R hsc_le_R hR_le1 hsep
  have hA := le_trans hbd hbd2
  -- the exterior work
  have hB2 := mul_le_mul_of_nonneg_left hextB (show 0 ≤ R⁻¹ * L from mul_nonneg (inv_nonneg.2 hRpos.le) hL0)
  have hcc : (N : ℝ) ^ (-c₁) * (N : ℝ) ^ c₁ = 1 := by rw [← Real.rpow_add hNpos]; simp
  have hRW : sc eW N / R ≤ (N : ℝ) ^ (-c₁) := by
    rw [div_le_iff₀ hRpos]
    calc sc eW N = (N : ℝ) ^ (-c₁) * ((N : ℝ) ^ c₁ * sc eW N) := by rw [← mul_assoc, hcc, one_mul]
      _ ≤ (N : ℝ) ^ (-c₁) * R := mul_le_mul_of_nonneg_left hR1 (Real.rpow_nonneg hNpos.le _)
  have hB3 : R⁻¹ * L * (C₀ * D.k * sc eW N) ≤ L * C₀ * D.k * (N : ℝ) ^ (-c₁) := by
    have e : R⁻¹ * L * (C₀ * D.k * sc eW N) = L * C₀ * D.k * (sc eW N / R) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hRW (mul_nonneg (mul_nonneg hL0 hC₀.le) hk0)
  have hfinal : (n' : ℝ) ≤ 2 * C * D.k * (N : ℝ) ^ (-(1 / 40000 : ℝ)) + L * C₀ * D.k * (N : ℝ) ^ (-c₁) := by
    exact hfam.trans (add_le_add hA (hB2.trans hB3))
  -- comparison of the exponents with `p = N^(-m/2)`
  set p : ℝ := (N : ℝ) ^ (-(m / 2)) with hp
  have hp0 : 0 ≤ p := Real.rpow_nonneg hNpos.le _
  have hpp : (N : ℝ) ^ (-m) = p * p := by
    rw [hp, ← Real.rpow_add hNpos]; congr 1; ring
  have hq : (N : ℝ) ^ (-(1 / 40000 : ℝ)) ≤ (N : ℝ) ^ (-m) :=
    Real.rpow_le_rpow_of_exponent_le hNx (by linarith)
  have hr : (N : ℝ) ^ (-c₁) ≤ (N : ℝ) ^ (-m) :=
    Real.rpow_le_rpow_of_exponent_le hNx (by linarith)
  have hKp : (2 * C + L * C₀) * p ≤ 1 := by
    have h1 := hN₃ N (by omega)
    have h2 : (N : ℝ) ^ (m / 2) * p = 1 := by
      rw [hp, ← Real.rpow_add hNpos]; simp
    calc (2 * C + L * C₀) * p ≤ (N : ℝ) ^ (m / 2) * p := mul_le_mul_of_nonneg_right h1 hp0
      _ = 1 := h2
  have h1 : 2 * C * D.k * (N : ℝ) ^ (-(1 / 40000 : ℝ)) ≤ 2 * C * D.k * (p * p) := by
    rw [← hpp]; exact mul_le_mul_of_nonneg_left hq (mul_nonneg (mul_nonneg (by norm_num) hCpos.le) hk0)
  have h2 : L * C₀ * D.k * (N : ℝ) ^ (-c₁) ≤ L * C₀ * D.k * (p * p) := by
    rw [← hpp]; exact mul_le_mul_of_nonneg_left hr (mul_nonneg (mul_nonneg hL0 hC₀.le) hk0)
  have key : (2 * C + L * C₀) * p * (D.k * p) ≤ 1 * (D.k * p) :=
    mul_le_mul_of_nonneg_right hKp (mul_nonneg hk0 hp0)
  have e2 : (2 * C + L * C₀) * p * (D.k * p) = 2 * C * D.k * (p * p) + L * C₀ * D.k * (p * p) := by ring
  linarith [hfinal, h1, h2, key, e2]

end ChaosF.Proofs
