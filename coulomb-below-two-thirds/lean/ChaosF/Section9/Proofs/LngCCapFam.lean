module

public import ChaosF.Section9.Proofs.LngCCapDefs
public import ChaosF.Section9.Proofs.LngCCapChoose
public import ChaosF.Section9.Proofs.LngCShellFloorHit

/-! The positive floor-box impulses give an admissible weighted family on one slab. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 MeasureTheory Set Classical

theorem lngC_cap_fam {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}
    (P : Pm) (D : Block N) (hD : S9.Physical D T pad f) (hN : 2 ≤ N)
    (hpad : D.tf < pad) (H : Entries N) (z U w a σ τ : ℝ) (m : ℕ) (hm : 7 ≤ m)
    (hLv : 8 ≤ P.Lv N) (hcut : sc xb N ≤ lngC_width N z U) (hU : 0 < U)
    (hw : 0 < w) (hw1 : w ≤ 1) (hwU : w ≤ U) (ha : 0 < a) (ha1 : a ≤ 1)
    (hal : a ≤ lngC_slabLen N z U) (hwidth : 4*a*w ≤ P.Lv N * lngC_width N z U)
    (hσ : 0 ≤ σ) (hst : σ ≤ τ) (ht : τ ≤ D.tf) (ht1 : τ ≤ 1) (hta : τ ≤ σ + a)
    (hσT : σ + lngC_slabLen N z U ≤ 3 * sc xT N)
    (hbox : ∀ u ∈ Icc 0 τ, ∀ i, ‖D.γ u i‖ ≤ (N:ℝ)^3)
    (hvel : ∀ u ∈ Icc 0 τ, ∀ i, u ≤ entry D H i → ‖(D.γ u i).2 - (D.bar u i).2‖ ≤ U) :
    ∃ (𝒞 : Finset cp_Lat) (j : cp_Lat → Fin N),
      (∀ e ∈ 𝒞, ∃ u ∈ Icc σ τ, u < entry D H (j e) ∧ ∃ i ∈ cur D H u,
        lngC_ShellContact D U u i (j e) ∧ lngC_floor a w (u - σ) e (D.γ u i).1 (D.γ u i).2) ∧
      (∀ e ∈ 𝒞, 0 ≤ lngC_cap_om D H U w a σ τ e (j e)) ∧
      lngC_cap_Fam P D H z U m (∑ e ∈ 𝒞, lngC_cap_om D H U w a σ τ e (j e)) σ τ := by
  obtain ⟨C, j, hwit, hnonneg, hmax⟩ := lngC_cap_choose D hD hN hpad H U w a σ τ hσ hst ht
  refine ⟨C, j, hwit, hnonneg, ?_⟩
  have htest (e : C) : ∃ tube : S3.VisitTest,
      lngC_ShellTubeOk (N := N) P z U m tube ∧
      ∀ i l u, u ∈ Icc σ (σ + a) → lngC_ShellContact D U u l i →
        lngC_floor a w (u - σ) e (D.γ u l).1 (D.γ u l).2 →
        ‖(D.γ u i).2 - (D.bar u i).2‖ ≤ U → lngC_ShellTubeHit P D U i tube u := by
    obtain ⟨u, hu, _, i, _, _, hf⟩ := hwit e e.2
    have hnorm := hbox u ⟨hσ.trans hu.1, hu.2⟩ i
    change ‖((D.γ u i).1, (D.γ u i).2)‖ ≤ _ at hnorm
    rw [Prod.norm_mk] at hnorm
    obtain ⟨hx, hv⟩ := max_le_iff.mp hnorm
    have hs : |u - σ| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]; linarith [hu.2]
    have hx' : ‖(D.γ u i).1‖ ≤ (N : ℝ) ^ (3 : ℝ) := by rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]; exact hx
    have hv' : ‖(D.γ u i).2‖ ≤ (N : ℝ) ^ (3 : ℝ) := by rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]; exact hv
    obtain ⟨hp, hs'⟩ := lngC_shell_floor_bounds hN ha hw ha1 hw1 hs hf hx' hv'
    exact lngC_shell_floor_hit hN P D z U σ m hm a ha hal w hw hwU e
      (by rw [show (6 : ℝ) = (6 : ℕ) by norm_num, Real.rpow_natCast] at hp; exact hp)
      (by rw [show (6 : ℝ) = (6 : ℕ) by norm_num, Real.rpow_natCast] at hs'; exact hs')
      hwidth hσ (hst.trans ht1) hσT hU hLv hcut
  choose tube hok hhit using htest
  let ω (e : cp_Lat) := lngC_cap_om D H U w a σ τ e (j e)
  refine ⟨C.card, fun k => tube (C.equivFin.symm k), fun k => ω (C.equivFin.symm k),
    fun k => ⟨hnonneg _ (C.equivFin.symm k).2, hok _⟩, ?_, ?_⟩
  · apply le_of_eq
    rw [← Finset.sum_coe_sort C ω]
    exact Equiv.sum_comp C.equivFin.symm (fun e : C => ω e)
  intro i _ t₁ h₁ t₂ h₂ he
  let Q (e : cp_Lat) := ∃ h : e ∈ C, ∃ u ∈ Icc t₁ t₂, lngC_ShellTubeHit P D U i (tube ⟨e, h⟩) u
  have hreindex : ∑ k ∈ Finset.univ.filter (fun k : Fin C.card =>
      ∃ u ∈ Icc t₁ t₂, lngC_ShellTubeHit P D U i (tube (C.equivFin.symm k)) u), ω (C.equivFin.symm k) =
      ∑ e ∈ C.filter Q, ω e := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_coe_sort C (fun e => if Q e then ω e else 0),
      ← Equiv.sum_comp C.equivFin.symm]
    apply Finset.sum_congr rfl
    intro k _
    have hq : (∃ u ∈ Icc t₁ t₂, lngC_ShellTubeHit P D U i (tube (C.equivFin.symm k)) u) ↔
        Q (C.equivFin.symm k) := ⟨fun h => ⟨(C.equivFin.symm k).2, h⟩, fun ⟨_, h⟩ => h⟩
    simp only [hq]
  rw [hreindex, lngC_shell_eq]
  obtain ⟨S, hcover, _, hmeas⟩ := lngC_floor_finite hD a w σ
  let g := fun e => lngC_cap_g D H U w a σ e i
  have hg₀ (e : cp_Lat) (u : ℝ) : 0 ≤ g e u := lngC_shell_piece_nonneg D H U _ i u
  have hg (e : cp_Lat) (b c : ℝ) (hb : 0 ≤ b) (hbc : b ≤ c) (hc : c ≤ τ) :
      IntervalIntegrable (g e) volume b c := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hbc]
    exact (lngC_shell_piece_integrable D hD hN (hD.range.1.trans_lt hpad)
      (add_lt_add_of_le_of_lt hD.start.2 hpad) H U _ (hmeas e) i ⟨hσ.trans hst, ht⟩).mono_set
      (Ioc_subset_Ioc hb hc)
  have h₁₀ : 0 ≤ t₁ := hσ.trans h₁.1
  have hdec : (∫ u in t₁..t₂, lngC_shell D H U i u) ≤ ∑ e ∈ S, ∫ u in t₁..t₂, g e u := by
    rw [← intervalIntegral.integral_finsetSum (fun e _ => hg e t₁ t₂ h₁₀ h₂.1 h₂.2)]
    have hshell : IntervalIntegrable (lngC_shell D H U i) volume t₁ t₂ := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h₂.1]
      exact (lngC_shell_integrable D hD hN (hD.range.1.trans_lt hpad)
        (add_lt_add_of_le_of_lt hD.start.2 hpad) H U i ⟨hσ.trans hst, ht⟩).mono_set
        (Ioc_subset_Ioc h₁₀ h₂.2)
    have hsum : IntervalIntegrable (fun u => ∑ e ∈ S, g e u) volume t₁ t₂ := by
      simpa only [Finset.sum_fn] using IntervalIntegrable.sum S (fun e _ => hg e t₁ t₂ h₁₀ h₂.1 h₂.2)
    refine intervalIntegral.integral_mono_on h₂.1 hshell hsum ?_
    intro u hu
    have huD : u ∈ Icc 0 D.tf := ⟨h₁₀.trans hu.1, hu.2.trans (h₂.2.trans ht)⟩
    rw [← Finset.sum_coe_sort S (fun e => g e u)]
    refine lngC_shell_piece_cover D H U (ι := S) _ i u ?_
    intro l _ _
    obtain ⟨e, heS, hf⟩ := hcover u huD l
    exact ⟨⟨e, heS⟩, huD, hf⟩
  have hmain (e : cp_Lat) : (∫ u in t₁..t₂, g e u) ≤ if e ∈ C ∧ Q e then ω e else 0 := by
    have hb : t₂ ≤ min τ (max σ (entry D H i)) := le_min h₂.2 (le_max_of_le_right he)
    have hIom : (∫ u in t₁..t₂, g e u) ≤ lngC_cap_om D H U w a σ τ e i :=
      intervalIntegral.integral_mono_interval h₁.1 h₂.1 hb (ae_of_all _ (hg₀ e))
        (hg e σ _ hσ (le_min hst (le_max_left _ _)) (min_le_left _ _))
    by_cases hp : 0 < ∫ u in t₁..t₂, g e u
    · have hC : e ∈ C := by
        by_contra hn
        have hh := (hIom.trans (hmax e i))
        rw [if_neg hn] at hh
        exact (not_lt_of_ge hh) hp
      have hwit' : ∃ u ∈ Icc t₁ t₂, 0 < g e u := by
        by_contra hn
        have hz : ∫ u in t₁..t₂, g e u = 0 := by
          rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun u hu => by
            rw [uIcc_of_le h₂.1] at hu
            exact le_antisymm (le_of_not_gt (fun hh => hn ⟨u, hu, hh⟩)) (hg₀ e u))]
          simp
        linarith
      obtain ⟨u, hu, hu'⟩ := hwit'
      obtain ⟨l, _, hc, ⟨_, hf⟩, _⟩ := lngC_shell_piece_contact D H U _ i u hu'
      have huS : u ∈ Icc σ τ := Icc_subset_Icc h₁.1 h₂.2 hu
      have hQ : Q e := ⟨hC, u, hu,
        hhit ⟨e, hC⟩ i l u ⟨huS.1, huS.2.trans hta⟩ hc hf
          (hvel u ⟨hσ.trans huS.1, huS.2⟩ i (hu.2.trans he))⟩
      rw [if_pos ⟨hC, hQ⟩]
      exact hIom.trans (by simpa only [if_pos hC] using hmax e i)
    · refine (le_of_not_gt hp).trans ?_
      split_ifs with hc
      · exact hnonneg e hc.1
      · exact le_rfl
  refine hdec.trans ((Finset.sum_le_sum fun e _ => hmain e).trans ?_)
  rw [← Finset.sum_filter]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he' => ?_) (fun e he' _ => ?_)
  · obtain ⟨_, hC, hQ⟩ := Finset.mem_filter.mp he'
    exact Finset.mem_filter.mpr ⟨hC, hQ⟩
  · exact hnonneg e (Finset.mem_filter.mp he').1

end ChaosF.Proofs
