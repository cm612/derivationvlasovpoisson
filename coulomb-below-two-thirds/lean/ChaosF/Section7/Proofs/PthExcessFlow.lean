module

public import ChaosF.Section7.Proofs.PthRegularFlow

@[expose] public section

namespace ChaosF.Proofs
open S6 S7 Set

/-- A radius bounding the step length and the elapsed time controls the positional mismatch. -/
theorem pth_excess_flow {N : ℕ} (F : Pred) (L : Restart N)
    (Z : ℝ → Config N) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf Λ : ℝ)
    (hN : 2 ≤ N) (h : F.Setup L.I.a P Bs T pad Cf cf N) (hok : L.Ok F Λ)
    (hz : F.E.Solution Z) (i : Fin N) (u : ℝ) (hu : u ∈ Icc F.α F.θ)
    (r : ℝ) (hr : L.I.h ≤ r) (hd : |u - L.I.b| ≤ r) :
    ‖(F.path L.I.b (Z L.I.b) i u).1 - (F.path L.I.a (Z L.I.a) i u).1‖ ≤
      r * ((1 + Real.exp (max 1 Cf)) * dvv F L Z i) := by
  obtain ⟨hh, hhℓ, hℓτ, hτ⟩ := pth_regular_flow_scales hN L hok.level
  have ha : 0 ≤ L.I.a := h.ok.start.trans hok.start
  have hbT := hok.suffix.trans (hok.stop.trans h.ok.stop)
  have hbT' : L.I.b ∈ Icc 0 F.E.T := ⟨ha.trans hok.order, hbT⟩
  have huT : u ∈ Icc 0 F.E.T := ⟨h.ok.start.trans hu.1, hu.2.trans h.ok.stop⟩
  have hwin (v : ℝ) (hv : v ∈ Icc 0 F.E.T) : v ∈ paddedWindow F.E.T pad :=
    ⟨by linarith [hv.1, h.env.data.pad_pos], by linarith [hv.2, h.env.data.pad_pos]⟩
  have hdvv := step_dvv_ge F L Z pad Cf cf h.env hz ha hok.order hbT i false L.I.b
    ⟨hok.order, le_rfl⟩
  let δ := dvv F L Z i
  let z₁ := Z L.I.b i
  let z₂ := F.E.φ L.I.b L.I.a (Z L.I.a i)
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hdvv
  have hpos : ‖z₁.1 - z₂.1‖ ≤ L.I.h * δ := by
    have hp := (norm_fst_le (L.I.dev F.E Z false L.I.b i)).trans hdvv
    change ‖L.I.h⁻¹ • (z₁.1 - z₂.1)‖ ≤ δ at hp
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le), inv_mul_le_iff₀ hh] at hp
    exact hp
  have hvel : ‖z₁.2 - z₂.2‖ ≤ δ := (norm_snd_le (L.I.dev F.E Z false L.I.b i)).trans hdvv
  have hphase : ‖z₁ - z₂‖ ≤ δ := by
    rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
    exact max_le (hpos.trans (mul_le_of_le_one_left hδ (hhℓ.trans (hℓτ.trans hτ)))) hvel
  have hbm : L.I.b ∈ Icc F.α F.θ := ⟨hok.start.trans hok.order, hok.suffix.trans hok.stop⟩
  have hdiff : |u - L.I.b| ≤ scTau N := by
    exact (abs_le.mpr ⟨by linarith [hu.1, hbm.2], by linarith [hu.2, hbm.1]⟩).trans h.ok.length
  have hK : 0 ≤ max 1 Cf := zero_le_one.trans (le_max_left _ _)
  have hexp : Real.exp (max 1 Cf * |u - L.I.b|) ≤ Real.exp (max 1 Cf) :=
    Real.exp_le_exp.mpr (mul_le_of_le_one_right hK (hdiff.trans hτ))
  have hprop := reference_position_propagation F.E.T pad Cf cf F.E h.env rfl L.I.b u hbT' huT z₁ z₂
  have hcomp : F.E.φ u L.I.b z₂ = F.E.φ u L.I.a (Z L.I.a i) :=
    h.env.flow.comp u (hwin u huT) L.I.b (hwin _ hbT') L.I.a (hwin _ ⟨ha, hok.order.trans hbT⟩) _
  rw [hcomp] at hprop
  refine hprop.trans ?_
  calc
    _ ≤ L.I.h * δ + δ * Real.exp (max 1 Cf) * r :=
      add_le_add hpos (mul_le_mul (mul_le_mul hphase hexp (by positivity) hδ)
        hd (abs_nonneg _) (by positivity))
    _ ≤ r * δ + δ * Real.exp (max 1 Cf) * r :=
      add_le_add (mul_le_mul_of_nonneg_right hr hδ) le_rfl
    _ = _ := by unfold δ; ring

/-- The same estimate localizes to the support of the marker. -/
theorem pth_excess_local {N : ℕ} (F : Pred) (L : Restart N)
    (Z : ℝ → Config N) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf Λ : ℝ)
    (hN : 2 ≤ N) (h : F.Setup L.I.a P Bs T pad Cf cf N) (hok : L.Ok F Λ)
    (hz : F.E.Solution Z) (i : Fin N) (u : ℝ) (hu : u ∈ Icc F.α F.θ) (hs : L.Em u ≠ 0) :
    ‖(F.path L.I.b (Z L.I.b) i u).1 - (F.path L.I.a (Z L.I.a) i u).1‖ ≤
      4 * L.h' * ((1 + Real.exp (max 1 Cf)) * dvv F L Z i) := by
  have hh := (pth_regular_flow_scales hN L hok.level).1
  have hh' : L.I.h ≤ L.h' := by
    rcases hok.level with ⟨hI, _, _, hmark⟩ | ⟨hI, _, _, hmark⟩
    · rw [hI, hmark, hMark]
      have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
      exact le_mul_of_one_le_left (by simpa only [hI] using hh.le)
        (Real.one_le_rpow hn (by norm_num [eta]))
    · rw [hI, hmark]
  have hlo : L.I.a - 3 * L.h' ≤ u := le_of_not_gt fun hlt => hs (hok.em_zero u (Or.inl hlt))
  have hhi : u ≤ L.I.b + 3 * L.h' := le_of_not_gt fun hlt => hs (hok.em_zero u (Or.inr hlt))
  exact pth_excess_flow F L Z P Bs T pad Cf cf Λ hN h hok hz i u hu (4 * L.h')
    (by linarith) (abs_le.mpr ⟨by linarith [hok.len], by linarith⟩)

end ChaosF.Proofs
