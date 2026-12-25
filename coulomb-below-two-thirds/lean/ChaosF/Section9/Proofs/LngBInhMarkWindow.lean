module

public import ChaosF.Section3.Proofs.MkLargeG
public import ChaosF.Section3.WorkUnif
public import ChaosF.Section9.Proofs.LngBInhMarkData

/-! # Counting large marking classes with nonzero exterior occupation allowance -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical Filter Topology

theorem lngB_inh_window (hB : Work.ScoreBumpsUnif) (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (hζc : ContinuousOn ζ (Ici 0))
    (C₀ : ℝ) (hC₀ : 0 < C₀) (D : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (P : Work.Pars) (A : Finset (Fin N))
      (entry : Fin N → ℝ) (γ : ℝ → Config N) (tf a b Λ U cr : ℝ) (n : ℕ) (c : Fin n → Phase) (τ : Fin n → ℝ),
      Work.Data ζ P (1 / 100000) C₀ D A entry γ tf → 0 ≤ a → a ≤ b → b ≤ tf → P.U ≤ U → U ≤ 1 →
      U ≤ (N : ℝ) ^ (D : ℝ) → Λ ≤ U → P.Th * P.ε = Λ → b - a ≤ Λ / U → (n : ℝ) ≤ P.k → (∀ α, τ α ∈ Icc a b) →
      (∀ α α', α ≠ α' → 100 ≤ max (‖(c α).1 - (c α').1‖ / Λ) (‖(c α).2 - (c α').2‖ / U)) →
      (∀ α, cr ≤ ∑ i ∈ A, mkl_b Λ U (c α).1 (c α).2 (τ α - a) (γ (τ α) i)) →
      (n : ℝ) * cr ≤ C * P.k := by
  obtain ⟨L, hL0, hL⟩ := vlc_grad_bound
  obtain ⟨Cz,_,hCz⟩ := hζ.exists_bound
  obtain ⟨C1, hC1, N1, hB1⟩ := hB Cz 0 0 0 0 (1 / 100000) C₀ (1 / 400000)
    (by unfold sigmaStar eta; norm_num) hC₀ (by unfold sigmaStar eta; norm_num) D vlc_psi vlc_psi_contDiff
    (fun x hx => vlc_psi_one hx) (fun x hx => vlc_psi_zero hx) vlc_psi_range
  have hlim : Tendsto (fun x : ℝ => x ^ (-(1 / 400000 : ℝ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have hev := (hlim.comp tendsto_natCast_atTop_atTop).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / (2 * C1) by positivity))
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.1 hev
  refine ⟨2 + 2 * L * C₀, by have := mul_nonneg hL0 hC₀.le; linarith, max N1 N2, fun N hN hN2' => ?_⟩
  intro P A entry γ tf a b Λ U cr n c τ hdata ha hab hbT hW hU1 hUD hΛU hΛeq hwin hn hτ hsep hcr
  have hN1 : N1 ≤ N := le_trans (le_max_left _ _) hN
  have hNN2 : N2 ≤ N := le_trans (le_max_right _ _) hN
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hk1 : 1 ≤ P.k := hdata.pos.2.2.1
  have hε : 0 < P.ε := hdata.pos.2.1
  have hU0 : 0 < U := lt_of_lt_of_le hdata.pos.1 hW
  have hTh : 1 ≤ P.Th := le_trans hk1 hdata.horizon.2.2.1
  have hΛpos : 0 < Λ := by rw [← hΛeq]; exact mul_pos (by linarith) hε
  have hhor : b - a ≤ P.Th * (P.ε / U) := by rw [← mul_div_assoc, hΛeq]; exact hwin
  have hint := mkl_hint hζc hε hdata.horizon.1 hdata.system A
  have hd' := lngB_inh_mark_data hdata hC₀.le ha hab hbT hW hUD hhor hint
  set P' : Work.Pars := ⟨U, P.ε, P.k, P.Th, P.κ * (U / P.U)⟩ with hP'
  have hth : P'.Th * (P'.ε / P'.U) ≤ 1 := by
    show P.Th * (P.ε / U) ≤ 1
    rw [← mul_div_assoc, hΛeq]
    exact div_le_one_of_le₀ hΛU hU0.le
  have hsep' : ∀ α α', α ≠ α' → 100 ≤ max (‖(c α).1 - (c α').1‖ / (P.Th * P.ε)) (‖(c α).2 - (c α').2‖ / U) := by
    rw [hΛeq]; exact hsep
  have hτ' : ∀ α, τ α - a ∈ Icc 0 (b - a) := fun α =>
    ⟨by linarith [(hτ α).1], by linarith [(hτ α).2]⟩
  have hB2 := hB1 ζ hζ hCz N hN1 hN2' P' A (fun _ => 0) (fun u => γ (a + u)) (b - a) hd' hU1 hth
  have hmid := (hB2.2 n c (fun α => τ α - a) hn hτ').1 hsep'
  have hZeq : P'.Th * P'.ε / 2 = Λ / 2 := by
    show P.Th * P.ε / 2 = Λ / 2
    rw [hΛeq]
  rw [hZeq] at hmid
  have hg := mkl_gain_le (P := P') (N := N) (Δ := 1 / 100000) hk1 hU0 hε hN1r (by norm_num) hd'.small
  have hpow : (N : ℝ) ^ (1 / 400000 : ℝ) * (N : ℝ) ^ (-(1 / 100000 / 2 : ℝ)) = (N : ℝ) ^ (-(1 / 400000 : ℝ)) := by
    rw [← Real.rpow_add (by linarith)]
    norm_num
  have hsmall := hN2 N hNN2
  have hC1N : 0 ≤ C1 * (N : ℝ) ^ (1 / 400000 : ℝ) := by positivity
  have hZb : |Work.ZB ζ P' A (fun _ => 0) (fun u => γ (a + u)) (b - a)
      (fun u z => gradient (fun v => Work.bumps vlc_psi (Λ / 2) U c (fun α => τ α - a) True u (z.1, v)) z.2)| ≤ P.k := by
    calc _ ≤ C1 * (N : ℝ) ^ (1 / 400000 : ℝ) * (Work.gain P' N / P'.U ^ 2) := by
          rw [← mul_div_assoc]; exact hmid
      _ ≤ C1 * (N : ℝ) ^ (1 / 400000 : ℝ) * (2 * P.k * (N : ℝ) ^ (-(1 / 100000 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hg hC1N
      _ = 2 * C1 * P.k * ((N : ℝ) ^ (1 / 400000 : ℝ) * (N : ℝ) ^ (-(1 / 100000 / 2 : ℝ))) := by ring
      _ = 2 * C1 * P.k * (N : ℝ) ^ (-(1 / 400000 : ℝ)) := by rw [hpow]
      _ ≤ 2 * C1 * P.k * (1 / (2 * C1)) :=
          mul_le_mul_of_nonneg_left hsmall.le (by have := mul_nonneg hC1.le (by linarith : (0 : ℝ) ≤ P.k); linarith)
      _ = P.k := by field_simp
  have hfam := mkl_family (ζ := ζ) (k := P.k) (t := b - a) (cr := cr) hζc P' A c (fun α => τ α - a) hε hΛpos
    hU0 hL (by linarith) (by linarith) hd'.system (by linarith [hdata.card]) hτ' hsep
    (by
      intro α
      have e : a + (τ α - a) = τ α := by ring
      simp only [e]
      exact hcr α)
  have hext : 2 * L / U * ∫ u in (0 : ℝ)..(b - a), ∑ i ∈ A, ‖Work.acc ζ P.ε A ((fun u => γ (a + u)) u) i‖
      ≤ 2 * L * C₀ * P.k := by
    have hI := hd'.exterior
    calc _ ≤ 2 * L / U * (C₀ * P.k * U) := mul_le_mul_of_nonneg_left hI (div_nonneg (by linarith) hU0.le)
      _ = 2 * L * C₀ * P.k := by field_simp
  have e2 : (2 + 2 * L * C₀) * P.k = P.k + P.k + 2 * L * C₀ * P.k := by ring
  rw [e2]
  linarith [hfam, hZb, hext]


theorem lngB_inh_window' (hB : Work.ScoreBumpsUnif) (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (hζc : ContinuousOn ζ (Ici 0))
    (C₀ : ℝ) (hC₀ : 0 < C₀) (D : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (P : Work.Pars) (A : Finset (Fin N))
      (entry : Fin N → ℝ) (γ : ℝ → Config N) (tf a b Λ U cr : ℝ) (n : ℕ) (c : Fin n → Phase) (τ : Fin n → ℝ),
      Work.Data ζ P (1 / 100000) C₀ D A entry γ tf → 0 ≤ a → a ≤ b → b ≤ tf → P.U ≤ U → U ≤ 1 →
      U ≤ (N : ℝ) ^ (D : ℝ) → Λ ≤ U → P.Th * P.ε = Λ → b - a ≤ Λ / U → (N : ℝ) ^ (1 / 25 : ℝ) ≤ cr →
      (∀ α, τ α ∈ Icc a b) → (∀ α α', α ≠ α' → 100 ≤ max (‖(c α).1 - (c α').1‖ / Λ) (‖(c α).2 - (c α').2‖ / U)) →
      (∀ α, cr ≤ ∑ i ∈ A, mkl_b Λ U (c α).1 (c α).2 (τ α - a) (γ (τ α) i)) →
      (n : ℝ) * cr ≤ C * P.k := by
  obtain ⟨C, hC, N₁, hW⟩ := lngB_inh_window hB ζ hζ hζc C₀ hC₀ D
  obtain ⟨N₂, hN₂⟩ := sp_absorb (2 * C + 1) (1 / 25 : ℝ) (by norm_num)
  refine ⟨C, hC, max N₁ N₂, fun N hN hN2 P A entry γ tf a b Λ U cr n c τ hd ha hab hbT hU hU1 hUD hΛU hΛe
    hhor hcr hτ hsep hc => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN2' : N₂ ≤ N := le_trans (le_max_right _ _) hN
  have hcrbig : 2 * C + 1 ≤ cr := (hN₂ N hN2').trans hcr
  have hkpos : 0 < P.k := lt_of_lt_of_le one_pos (hd.pos.2.2.1)
  have hnk : (n : ℝ) ≤ P.k := by
    by_contra hlt
    have hlt' : P.k < n := not_le.1 hlt
    have hmn' : (⌊P.k⌋₊ : ℝ) < n := lt_of_le_of_lt (Nat.floor_le hkpos.le) hlt'
    have hmn : ⌊P.k⌋₊ ≤ n := by exact_mod_cast hmn'.le
    have hm1 : (1 : ℝ) ≤ ⌊P.k⌋₊ := by
      have : 1 ≤ ⌊P.k⌋₊ := Nat.le_floor (by simpa using hd.pos.2.2.1)
      exact_mod_cast this
    have hmk : P.k < ⌊P.k⌋₊ + 1 := Nat.lt_floor_add_one P.k
    have hk2 : P.k ≤ 2 * (⌊P.k⌋₊ : ℝ) := by linarith
    have hres := hW N hN1 hN2 P A entry γ tf a b Λ U cr ⌊P.k⌋₊ (fun α => c (Fin.castLE hmn α))
      (fun α => τ (Fin.castLE hmn α)) hd ha hab hbT hU hU1 hUD hΛU hΛe hhor (Nat.floor_le hkpos.le)
      (fun α => hτ _) (fun α α' h => hsep _ _ (fun e => h (Fin.castLE_injective hmn e)))
      (fun α => hc _)
    have h3 : cr * P.k ≤ 2 * C * P.k := by nlinarith
    have h4 : cr ≤ 2 * C := le_of_mul_le_mul_right h3 hkpos
    linarith
  exact hW N hN1 hN2 P A entry γ tf a b Λ U cr n c τ hd ha hab hbT hU hU1 hUD hΛU hΛe hhor hnk hτ hsep hc

/-- **The window count for a finite set of centres (`lngB_inh_window_fin`).**  The centres are transported by `Y`
(in the application `Y c = (Hf • c.1, c.2)`). -/
theorem lngB_inh_window_fin (hB : Work.ScoreBumpsUnif) (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (hζc : ContinuousOn ζ (Ici 0))
    (C₀ : ℝ) (hC₀ : 0 < C₀) (D : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (P : Work.Pars) (A : Finset (Fin N))
      (entry : Fin N → ℝ) (γ : ℝ → Config N) (tf a b Λ U cr : ℝ) (𝒞 : Finset Phase) (Y : Phase → Phase)
      (τ : Phase → ℝ),
      Work.Data ζ P (1 / 100000) C₀ D A entry γ tf → 0 ≤ a → a ≤ b → b ≤ tf → P.U ≤ U → U ≤ 1 →
      U ≤ (N : ℝ) ^ (D : ℝ) → Λ ≤ U → P.Th * P.ε = Λ → b - a ≤ Λ / U → (N : ℝ) ^ (1 / 25 : ℝ) ≤ cr →
      (∀ c ∈ 𝒞, τ c ∈ Icc a b) →
      (∀ c ∈ 𝒞, ∀ c' ∈ 𝒞, c ≠ c' → 100 ≤ max (‖(Y c).1 - (Y c').1‖ / Λ) (‖(Y c).2 - (Y c').2‖ / U)) →
      (∀ c ∈ 𝒞, cr ≤ ∑ i ∈ A, mkl_b Λ U (Y c).1 (Y c).2 (τ c - a) (γ (τ c) i)) →
      (𝒞.card : ℝ) * cr ≤ C * P.k := by
  obtain ⟨C, hC, N₀, hW⟩ := lngB_inh_window' hB ζ hζ hζc C₀ hC₀ D
  refine ⟨C, hC, N₀, fun N hN hN2 P A entry γ tf a b Λ U cr 𝒞 Y τ hd ha hab hbT hU hU1 hUD hΛU hΛe hhor
    hcr hτ hsep hc => ?_⟩
  let e := 𝒞.equivFin
  have hW' := hW N hN hN2 P A entry γ tf a b Λ U cr 𝒞.card (fun α => Y (e.symm α).1)
    (fun α => τ (e.symm α).1) hd ha hab hbT hU hU1 hUD hΛU hΛe hhor hcr
    (fun α => hτ _ (e.symm α).2)
    (fun α α' h => hsep _ (e.symm α).2 _ (e.symm α').2 (fun h' => h (e.symm.injective (Subtype.ext h'))))
    (fun α => hc _ (e.symm α).2)
  exact hW'

end ChaosF.Proofs
