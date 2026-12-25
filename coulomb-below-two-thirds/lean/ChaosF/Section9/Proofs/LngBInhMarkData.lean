module

public import ChaosF.Section3.Proofs.MkLargeA

/-! # Shifting the inherited work data to a marking window -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical

variable {N : ℕ}

lemma lngB_inh_mark_data {ζ : ℝ → ℝ} {P : Work.Pars} {Δ C₀ : ℝ} {D : ℕ} {A : Finset (Fin N)} {entry : Fin N → ℝ}
    {γ : ℝ → Config N} {T : ℝ} (h : Work.Data ζ P Δ C₀ D A entry γ T) (hC₀ : 0 ≤ C₀)
    {a b U : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T) (hU : P.U ≤ U) (hUD : U ≤ (N : ℝ) ^ (D : ℝ))
    (hhor : b - a ≤ P.Th * (P.ε / U))
    (hint : IntervalIntegrable (fun u => ∑ i ∈ A, ‖Work.acc ζ P.ε A (γ u) i‖) volume 0 T) :
    Work.Data ζ ⟨U, P.ε, P.k, P.Th, P.κ * (U / P.U)⟩ Δ C₀ D A (fun _ => 0) (fun u => γ (a + u)) (b - a) := by
  have hU0 : 0 < U := lt_of_lt_of_le h.pos.1 hU
  have hk1 : 1 ≤ P.k := h.pos.2.2.1
  have hk0 : 0 ≤ P.k := by linarith
  have hc : 0 ≤ charge N := by unfold charge; positivity
  have hb0 : 0 ≤ b - a := by linarith
  -- the exterior bound on the window
  have key : ∫ u in (0 : ℝ)..(b - a), ∑ i ∈ A, ‖Work.acc ζ P.ε A (γ (a + u)) i‖ ≤ C₀ * P.k * U := by
    have e1 : ∫ u in (0 : ℝ)..(b - a), ∑ i ∈ A, ‖Work.acc ζ P.ε A (γ (a + u)) i‖ =
        ∫ u in a..b, ∑ i ∈ A, ‖Work.acc ζ P.ε A (γ u) i‖ := by
      have := intervalIntegral.integral_comp_add_left (fun u => ∑ i ∈ A, ‖Work.acc ζ P.ε A (γ u) i‖) a
        (a := 0) (b := b - a)
      simp only [add_zero, add_sub_cancel] at this
      exact this
    have e2 : ∫ u in a..b, ∑ i ∈ A, ‖Work.acc ζ P.ε A (γ u) i‖ ≤
        ∫ u in (0 : ℝ)..T, ∑ i ∈ A, ‖Work.acc ζ P.ε A (γ u) i‖ :=
      intervalIntegral.integral_mono_interval ha hab hbT
        (Filter.Eventually.of_forall fun u => Finset.sum_nonneg fun i _ => norm_nonneg _) hint
    have e3 := h.exterior
    have e4 : C₀ * P.k * P.U ≤ C₀ * P.k * U :=
      mul_le_mul_of_nonneg_left hU (mul_nonneg hC₀ hk0)
    rw [e1]
    linarith
  refine
    { pos := ⟨hU0, h.pos.2.1, hk1, mul_nonneg h.pos.2.2.2 (div_nonneg hU0.le h.pos.1.le)⟩
      poly := ⟨le_trans h.poly.1 hU, hUD, h.poly.2.2.1, h.poly.2.2.2⟩
      card := h.card
      small := ?_
      horizon := ⟨by linarith, hhor, h.horizon.2.2.1, h.horizon.2.2.2⟩
      system := mkl_system h.system ha hb0 (by linarith)
      box := ?_
      exterior := key
      exteriorB := ?_
      outside := ?_
      outside_small := ?_ }
  · have hdiv : charge N / P.ε / U ^ 2 ≤ charge N / P.ε / P.U ^ 2 :=
      div_le_div_of_nonneg_left (div_nonneg hc h.pos.2.1.le) (pow_pos h.pos.1 2) (pow_le_pow_left₀ h.pos.1.le hU 2)
    exact le_trans (mul_le_mul_of_nonneg_left hdiv hk0) h.small
  · intro i t ht
    exact h.box i (a + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · have hm : ∀ u ∈ Icc (0 : ℝ) (b - a), Sparse.members A (fun _ => 0) u = A :=
      fun u hu => Finset.filter_true_of_mem (fun i _ => hu.1)
    refine le_trans (le_of_eq ?_) key
    apply intervalIntegral.integral_congr
    intro u hu
    have hu' : u ∈ Icc (0 : ℝ) (b - a) := by rwa [uIcc_of_le hb0] at hu
    simp only [hm u hu']
  · intro i hi t₁ ht₁ t₂ ht₂
    have h1 := h.outside i hi (a + t₁) ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩ (a + t₂)
      ⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩
    have e := intervalIntegral.integral_comp_add_left
      (fun u => ∑ l ∈ Finset.univ.filter (fun l => l ∉ A), ((1 + ‖(γ u i).1 - (γ u l).1‖ / P.ε) ^ 3)⁻¹) a
      (a := t₁) (b := t₂)
    refine le_trans (le_of_eq e) (le_of_le_of_eq h1 ?_)
    change C₀ * (logScale N ^ 4 * (a + t₂ - (a + t₁)) + P.κ * (P.ε / P.U)) =
      C₀ * (logScale N ^ 4 * (t₂ - t₁) + (P.κ * (U / P.U)) * (P.ε / U))
    rw [show (P.κ * (U / P.U)) * (P.ε / U) = P.κ * (P.ε / P.U) by field_simp [hU0.ne']]
    ring
  · change (P.κ * (U / P.U)) * Real.sqrt (charge N / P.ε / U ^ 2) ≤ (N : ℝ) ^ (-Δ)
    have he : (P.κ * (U / P.U)) * Real.sqrt (charge N / P.ε / U ^ 2) =
        P.κ * Real.sqrt (charge N / P.ε / P.U ^ 2) := by
      rw [Real.sqrt_div (div_nonneg hc h.pos.2.1.le), Real.sqrt_div (div_nonneg hc h.pos.2.1.le),
        Real.sqrt_sq hU0.le, Real.sqrt_sq h.pos.1.le]
      field_simp [hU0.ne', h.pos.1.ne']
    rw [he]
    exact h.outside_small

lemma lngB_inh_mark_delta {ζ : ℝ → ℝ} {P : Work.Pars} {C₀ : ℝ} {D : ℕ}
    {A : Finset (Fin N)} {entry : Fin N → ℝ} {γ : ℝ → Config N} {T : ℝ}
    (h : Work.Data ζ P (1 / 10000) C₀ D A entry γ T) (hN : 2 ≤ N) :
    Work.Data ζ P (1 / 100000) C₀ D A entry γ T := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hpow : (N : ℝ) ^ (-(1 / 10000 : ℝ)) ≤ (N : ℝ) ^ (-(1 / 100000 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  exact ⟨h.pos, h.poly, h.card, h.small.trans hpow, h.horizon, h.system, h.box, h.exterior,
    h.exteriorB, h.outside, h.outside_small.trans hpow⟩

end ChaosF.Proofs
