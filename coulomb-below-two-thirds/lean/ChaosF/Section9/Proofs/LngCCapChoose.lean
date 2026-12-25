module

public import ChaosF.Section9.Proofs.LngCCapSlab

@[expose] public section

namespace ChaosF.Proofs
open S3 (Block Entries)
open S9 MeasureTheory Set Classical

variable {N : ℕ}

/-- A positive box impulse has a witness before the entry. -/
lemma lngC_cap_wit (D : Block N) (H : Entries N) (U w a σ τ2 : ℝ) (e : cp_Lat) (j : Fin N) (hστ : σ ≤ τ2)
    (h : 0 < lngC_cap_om D H U w a σ τ2 e j) :
    ∃ u ∈ Icc σ τ2, u < entry D H j ∧ lngC_cap_g D H U w a σ e j u ≠ 0 := by
  by_contra hc
  have hσb : σ ≤ min τ2 (max σ (entry D H j)) := le_min hστ (le_max_left _ _)
  have h0 : lngC_cap_om D H U w a σ τ2 e j = 0 := by
    refine intervalIntegral.integral_zero_ae ?_
    have hcount : ({min τ2 (max σ (entry D H j))} : Set ℝ).Countable := countable_singleton _
    filter_upwards [hcount.ae_notMem volume] with u hu huI
    rw [uIoc_of_le hσb] at huI
    have hlt : u < min τ2 (max σ (entry D H j)) := lt_of_le_of_ne huI.2 hu
    have h2 : u < max σ (entry D H j) := lt_of_lt_of_le hlt (min_le_right _ _)
    have h3 : u < entry D H j := by
      rcases lt_max_iff.1 h2 with h4 | h4
      · exact absurd huI.1 (not_lt.2 h4.le)
      · exact h4
    by_contra h5
    exact hc ⟨u, ⟨huI.1.le, (hlt.trans_le (min_le_left _ _)).le⟩, h3, h5⟩
  rw [h0] at h
  exact lt_irrefl _ h

/-- Retain the boxes with positive impulse and select a maximal target in each box. -/
theorem lngC_cap_choose {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ} (D : Block N)
    (hD : S9.Physical D T pad f) (hN : 2 ≤ N) (_hpad : D.tf < pad) (H : Entries N)
    (U w a σ τ : ℝ) (_hσ : 0 ≤ σ) (hst : σ ≤ τ) (_ht : τ ≤ D.tf) :
    ∃ (𝒞 : Finset cp_Lat) (j : cp_Lat → Fin N),
      (∀ e ∈ 𝒞, ∃ u ∈ Icc σ τ, u < entry D H (j e) ∧ ∃ i ∈ cur D H u,
        lngC_ShellContact D U u i (j e) ∧ lngC_floor a w (u - σ) e (D.γ u i).1 (D.γ u i).2) ∧
      (∀ e ∈ 𝒞, 0 ≤ lngC_cap_om D H U w a σ τ e (j e)) ∧
      (∀ e : cp_Lat, ∀ i : Fin N, lngC_cap_om D H U w a σ τ e i ≤
        if e ∈ 𝒞 then lngC_cap_om D H U w a σ τ e (j e) else 0) := by
  obtain ⟨S, hcover, _, _⟩ := lngC_floor_finite hD a w σ
  let ω := lngC_cap_om D H U w a σ τ
  have hwit (e : cp_Lat) (j : Fin N) (he : 0 < ω e j) :
      ∃ u ∈ Icc σ τ, u < entry D H j ∧ ∃ i ∈ cur D H u, lngC_ShellContact D U u i j ∧
        u ∈ Icc 0 D.tf ∧ lngC_floor a w (u - σ) e (D.γ u i).1 (D.γ u i).2 := by
    obtain ⟨u, hu, huj, hne⟩ := lngC_cap_wit D H U w a σ τ e j hst he
    have hpos : 0 < lngC_cap_g D H U w a σ e j u :=
      lt_of_le_of_ne (lngC_shell_piece_nonneg ..) hne.symm
    obtain ⟨i, hi, hc, hp, _⟩ := lngC_shell_piece_contact D H U _ j u hpos
    exact ⟨u, hu, huj, i, hi, hc, hp⟩
  have hmem (e : cp_Lat) (j : Fin N) (he : 0 < ω e j) : e ∈ S := by
    obtain ⟨u, _, _, i, _, _, hu, hfloor⟩ := hwit e j he
    obtain ⟨e', he', hfloor'⟩ := hcover u hu i
    have heq : e' = e := Prod.ext
      (funext fun c => (hfloor' c).1.symm.trans (hfloor c).1)
      (funext fun c => (hfloor' c).2.symm.trans (hfloor c).2)
    rwa [heq] at he'
  have hmax (e : cp_Lat) : ∃ j : Fin N, ∀ i : Fin N, ω e i ≤ ω e j := by
    obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (ω e)
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    exact ⟨j, fun i => hj i (Finset.mem_univ i)⟩
  choose j hj using hmax
  let C := S.filter (fun e => 0 < ω e (j e))
  have hpos (e : cp_Lat) (he : e ∈ C) : 0 < ω e (j e) := (Finset.mem_filter.mp he).2
  refine ⟨C, j, ?_, fun e he => (hpos e he).le, ?_⟩
  · intro e he
    obtain ⟨u, hu, huj, i, hi, hc, _, hf⟩ := hwit e (j e) (hpos e he)
    exact ⟨u, hu, huj, i, hi, hc, hf⟩
  · intro e i
    by_cases he : e ∈ C
    · rw [ite_eq_left he]
      exact hj e i
    · rw [ite_eq_right he]
      apply le_of_not_gt
      intro hi
      exact he (Finset.mem_filter.mpr ⟨hmem e i hi, hi.trans_le (hj e i)⟩)

end ChaosF.Proofs
