module

public import ChaosF.Section7.Proofs.PthRegularFlow

/-! # Reference-position comparison on the full path frame -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set

theorem pth_large_flow_one {N : ℕ} (F : Pred) (L : Restart N)
    (Z : ℝ → Config N) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf Λ : ℝ)
    (hN : 2 ≤ N) (h : F.Setup L.I.a P Bs T pad Cf cf N) (hok : L.Ok F Λ)
    (hz : F.E.Solution Z) (i : Fin N) (u : ℝ) (hu : u ∈ Icc F.α F.θ) :
    ‖(F.path L.I.b (Z L.I.b) i u).1 - (F.path L.I.a (Z L.I.a) i u).1‖ ≤
      (1 + Real.exp (max 1 Cf)) * (scTau N * dvv F L Z i) := by
  obtain ⟨hh, hhℓ, hℓτ, hτ⟩ := pth_regular_flow_scales hN L hok.level
  have ha : 0 ≤ L.I.a := h.ok.start.trans hok.start
  have hbθ := hok.suffix.trans hok.stop
  have hbT := hbθ.trans h.ok.stop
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
  have hbα := hok.start.trans hok.order
  have hdiff : |u - L.I.b| ≤ scTau N := by
    apply (abs_le.mpr ?_).trans h.ok.length
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hK : 0 ≤ max 1 Cf := zero_le_one.trans (le_max_left _ _)
  have hexp : Real.exp (max 1 Cf * |u - L.I.b|) ≤ Real.exp (max 1 Cf) :=
    Real.exp_le_exp.mpr (mul_le_of_le_one_right hK (hdiff.trans hτ))
  have hprop := reference_position_propagation F.E.T pad Cf cf F.E h.env rfl L.I.b u hbT' huT z₁ z₂
  have hcomp : F.E.φ u L.I.b z₂ = F.E.φ u L.I.a (Z L.I.a i) :=
    h.env.flow.comp u (hwin u huT) L.I.b (hwin _ hbT') L.I.a (hwin _ ⟨ha, hok.order.trans hbT⟩) _
  rw [hcomp] at hprop
  refine hprop.trans ?_
  calc
    _ ≤ L.I.h * δ + δ * Real.exp (max 1 Cf) * scTau N :=
      add_le_add hpos (mul_le_mul (mul_le_mul hphase hexp (by positivity) hδ)
        hdiff (abs_nonneg _) (by positivity))
    _ ≤ scTau N * δ + δ * Real.exp (max 1 Cf) * scTau N :=
      add_le_add (mul_le_mul_of_nonneg_right (hhℓ.trans hℓτ) hδ) le_rfl
    _ = _ := by unfold δ; ring

theorem pth_large_flow {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf Λ : ℝ) (hN : 2 ≤ N)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) (hok : L.Ok F Λ) (hz : F.E.Solution Z)
    (i j : Fin N) (b b' : Bool) (u : ℝ) (hu : u ∈ Icc F.α F.θ) :
    ‖(F.rel (L.I.from' b) (Z (L.I.from' b)) i j u).1‖ ≤
      ‖(F.rel (L.I.from' b') (Z (L.I.from' b')) i j u).1‖ +
        (1 + Real.exp (max 1 Cf)) * (scTau N * dvv F L Z i + scTau N * dvv F L Z j) := by
  let R := fun w : Bool => (F.rel (L.I.from' w) (Z (L.I.from' w)) i j u).1
  let K := (1 + Real.exp (max 1 Cf)) * (scTau N * dvv F L Z i + scTau N * dvv F L Z j)
  have hR : ‖R true - R false‖ ≤ K := by
    dsimp only [R, K, Step.from', Bool.false_eq_true, ite_false, ite_true, Pred.rel, Prod.fst_sub]
    rw [sub_sub_sub_comm, mul_add]
    exact (norm_sub_le _ _).trans (add_le_add
      (pth_large_flow_one F L Z P Bs T pad Cf cf Λ hN h hok hz i u hu)
      (pth_large_flow_one F L Z P Bs T pad Cf cf Λ hN h hok hz j u hu))
  have hK := (norm_nonneg _).trans hR
  have hpair : ‖R b - R b'‖ ≤ K := by
    cases b <;> cases b'
    · simpa only [sub_self, norm_zero] using hK
    · rw [norm_sub_rev]
      exact hR
    · exact hR
    · simpa only [sub_self, norm_zero] using hK
  change ‖R b‖ ≤ ‖R b'‖ + K
  rw [← sub_add_cancel (R b) (R b')]
  exact ((norm_add_le _ _).trans (add_le_add hpair le_rfl)).trans_eq (add_comm _ _)

end ChaosF.Proofs
