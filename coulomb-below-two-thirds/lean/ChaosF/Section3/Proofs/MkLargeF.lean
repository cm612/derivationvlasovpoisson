module

public import ChaosF.Section3.Proofs.MkLargeA
public import ChaosF.Section3.Proofs.MkLargeD
public import ChaosF.Section3.Proofs.MkLargeE
public import ChaosF.Section3.Proofs.VelA
public import ChaosF.Section3.Proofs.VelC1

/-! # Part F, Section 3: the window core for the large centres (FILE MkLargeF, prefix `mkl_`)

* `mkl_gain_le`: `gain / U² ≤ 2 k N^{-Δ/2}` from the smallness `k · charge/(ε U²) ≤ N^{-Δ}`.
* `mkl_window`: one window `[a, b]`, speed unit `U ≥ P.U` with `Λ ≤ U`, a finite separated family of `n ≤ k` centres
  `(Hf c.1, c.2)` with crowds `cr` at times `τ α ∈ [a, b]`: `n · cr ≤ C k`.  The proof shifts the data to the window
  (`mkl_data`), applies the middle claim of `vlc_BumpsStmt` (`hB`) to the internal work, and the balance `mkl_family`
  to the centres; the exterior term is `≤ 2 L C₀ k`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- The gain divided by the square of the speed unit is at most `2 k N^{-Δ/2}`. -/
lemma mkl_gain_le {P : Work.Pars} {Δ : ℝ} (hk : 1 ≤ P.k) (hU : 0 < P.U) (hε : 0 < P.ε) (hN : (1 : ℝ) ≤ N)
    (hΔ : 0 ≤ Δ) (hsm : P.k * (charge N / P.ε / P.U ^ 2) ≤ (N : ℝ) ^ (-Δ)) :
    Work.gain P N / P.U ^ 2 ≤ 2 * P.k * (N : ℝ) ^ (-(Δ / 2)) := by
  have hk0 : 0 < P.k := by linarith
  have hN0 : 0 < (N : ℝ) := by linarith
  have hc : 0 ≤ charge N := by unfold charge; positivity
  have hcε : 0 ≤ charge N / P.ε := div_nonneg hc hε.le
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.sqrt (charge N / P.ε) / P.U := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (N : ℝ) ^ (-(Δ / 2)) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; exact div_nonneg (Real.sqrt_nonneg _) hU.le
  have hx2 : x ^ 2 = charge N / P.ε / P.U ^ 2 := by
    rw [hx, div_pow, Real.sq_sqrt hcε, div_div]
  have hgain : Work.gain P N / P.U ^ 2 = P.k ^ (3 / 2 : ℝ) * x + P.k ^ 2 * x ^ 2 := by
    rw [hx2, hx]
    unfold Work.gain Work.s
    rw [Real.sq_sqrt hcε]
    field_simp
  have hr0 : 0 ≤ r := by rw [hr]; exact Real.rpow_nonneg hN0.le _
  have hr2 : r ^ 2 = (N : ℝ) ^ (-Δ) := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    congr 1
    push_cast
    ring
  have hr1 : r ≤ 1 := by
    rw [hr]
    exact Real.rpow_le_one_of_one_le_of_nonpos hN (by linarith)
  have hkx : P.k * x ^ 2 ≤ (N : ℝ) ^ (-Δ) := by rw [hx2]; exact hsm
  have h32 : P.k ^ (3 / 2 : ℝ) = P.k * Real.sqrt P.k := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hk0, Real.rpow_one, Real.sqrt_eq_rpow]
  have hsk : (Real.sqrt P.k * x) ^ 2 ≤ r ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hk0.le, hr2]
    linarith
  have hsk' : Real.sqrt P.k * x ≤ r := by
    nlinarith [mul_nonneg (Real.sqrt_nonneg P.k) hx0]
  have hterm1 : P.k ^ (3 / 2 : ℝ) * x ≤ P.k * r := by
    rw [h32]
    calc P.k * Real.sqrt P.k * x = P.k * (Real.sqrt P.k * x) := by ring
      _ ≤ P.k * r := mul_le_mul_of_nonneg_left hsk' hk0.le
  have hterm2 : P.k ^ 2 * x ^ 2 ≤ P.k * r := by
    have e : P.k ^ 2 * x ^ 2 = P.k * (P.k * x ^ 2) := by ring
    rw [e]
    have hq : (N : ℝ) ^ (-Δ) ≤ r := by rw [← hr2]; nlinarith
    calc P.k * (P.k * x ^ 2) ≤ P.k * (N : ℝ) ^ (-Δ) := mul_le_mul_of_nonneg_left hkx hk0.le
      _ ≤ P.k * r := mul_le_mul_of_nonneg_left hq hk0.le
  rw [hgain, ← hr]
  linarith

/-- **The window core (`mkl_window`).** Let `hB` be the signed bump estimate.  For `N` large, a window `[a, b]` of the
data for `P` (with `P.U ≤ U ≤ 1`, `Λ = P.Th P.ε ≤ U`, `b - a ≤ Λ/U`), and `n ≤ k` centres `(Hf c.1, c.2)` separated
as in `mkl_family`, each with `cr ≤` the number of labels at its bump at time `τ α - a`: `n cr ≤ (2 + 2 L C₀) k`. -/
theorem mkl_window (hB : vlc_BumpsStmt) (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (hζc : ContinuousOn ζ (Ici 0))
    (C₀ : ℝ) (hC₀ : 0 < C₀) (D : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (P : Work.Pars) (A : Finset (Fin N))
      (entry : Fin N → ℝ) (γ : ℝ → Config N) (tf a b Λ U cr : ℝ) (n : ℕ) (c : Fin n → Phase) (τ : Fin n → ℝ),
      Work.Data ζ P (1 / 100000) C₀ D A entry γ tf → P.κ = 0 → 0 ≤ a → a ≤ b → b ≤ tf → P.U ≤ U → U ≤ 1 →
      U ≤ (N : ℝ) ^ (D : ℝ) → Λ ≤ U → P.Th * P.ε = Λ → b - a ≤ Λ / U → (n : ℝ) ≤ P.k → (∀ α, τ α ∈ Icc a b) →
      (∀ α α', α ≠ α' → 100 ≤ max (‖(c α).1 - (c α').1‖ / Λ) (‖(c α).2 - (c α').2‖ / U)) →
      (∀ α, cr ≤ ∑ i ∈ A, mkl_b Λ U (c α).1 (c α).2 (τ α - a) (γ (τ α) i)) →
      (n : ℝ) * cr ≤ C * P.k := by
  obtain ⟨L, hL0, hL⟩ := vlc_grad_bound
  obtain ⟨C1, hC1, N1, hB1⟩ := hB ζ hζ 0 0 0 0 (1 / 100000) C₀ (1 / 400000)
    (by unfold sigmaStar eta; norm_num) hC₀ (by unfold sigmaStar eta; norm_num) D vlc_psi vlc_psi_contDiff
    (fun x hx => vlc_psi_one hx) (fun x hx => vlc_psi_zero hx) vlc_psi_range
  have hlim : Tendsto (fun x : ℝ => x ^ (-(1 / 400000 : ℝ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have hev := (hlim.comp tendsto_natCast_atTop_atTop).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / (2 * C1) by positivity))
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.1 hev
  refine ⟨2 + 2 * L * C₀, by have := mul_nonneg hL0 hC₀.le; linarith, max N1 N2, fun N hN hN2' => ?_⟩
  intro P A entry γ tf a b Λ U cr n c τ hdata hκ ha hab hbT hW hU1 hUD hΛU hΛeq hwin hn hτ hsep hcr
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
  have hd' := mkl_data hdata hκ hC₀.le ha hab hbT hW hUD hhor hint
  set P' : Work.Pars := ⟨U, P.ε, P.k, P.Th, 0⟩ with hP'
  have hth : P'.Th * (P'.ε / P'.U) ≤ 1 := by
    show P.Th * (P.ε / U) ≤ 1
    rw [← mul_div_assoc, hΛeq]
    exact div_le_one_of_le₀ hΛU hU0.le
  have hsep' : ∀ α α', α ≠ α' → 100 ≤ max (‖(c α).1 - (c α').1‖ / (P.Th * P.ε)) (‖(c α).2 - (c α').2‖ / U) := by
    rw [hΛeq]; exact hsep
  have hτ' : ∀ α, τ α - a ∈ Icc 0 (b - a) := fun α =>
    ⟨by linarith [(hτ α).1], by linarith [(hτ α).2]⟩
  have hB2 := hB1 N hN1 hN2' P' A (fun _ => 0) (fun u => γ (a + u)) (b - a) hd' hU1 hth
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

end ChaosF.Proofs
