module

public import ChaosF.Section7.Proofs.PthStepPhysical

/-! # Full phase-space comparison across a restart -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set
set_option backward.isDefEq.respectTransparency false

private lemma pth_work_phase_propagation (E : Env) {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) (s u : ℝ) (hs : s ∈ Icc 0 E.T) (hu : u ∈ Icc 0 E.T)
    (z₁ z₂ : Phase) :
    ‖E.φ u s z₁ - E.φ u s z₂‖ ≤ ‖z₁ - z₂‖ * Real.exp (max 1 Cf * |u - s|) := by
  have hwin (v : ℝ) (hv : v ∈ Icc 0 E.T) : v ∈ paddedWindow E.T pad :=
    ⟨by linarith [hv.1, hE.data.pad_pos], by linarith [hv.2, hE.data.pad_pos]⟩
  have hs' := hwin s hs
  by_cases h : s ≤ u
  · have hδ := sub_nonneg.mpr h
    have hW (v : ℝ) (hv : v ∈ Icc s (s + (u - s))) : v ∈ paddedWindow E.T pad :=
      hwin v ⟨hs.1.trans hv.1, by linarith [hv.2, hu.2]⟩
    have hF (v : ℝ) (hv : v ∈ Icc s (s + (u - s))) (x y : Pos) :
        ‖RepulsiveChaos.E E.f v x - RepulsiveChaos.E E.f v y‖ ≤ Cf * ‖x - y‖ :=
      sp_E_lip E.T pad Cf cf E.f hE.data v (hW v hv) x y
    have h0 : ‖E.φ s s z₁ - E.φ s s z₂‖ ≤ ‖z₁ - z₂‖ := by rw [hE.flow.self s hs', hE.flow.self s hs']
    rw [abs_of_nonneg hδ]
    exact sp_gron Cf (u - s) ‖z₁ - z₂‖ s (fun v => E.φ v s z₁) (fun v => E.φ v s z₂)
      (RepulsiveChaos.E E.f) hδ (fun v hv => hE.flow.deriv s hs' v (hW v hv) z₁)
      (fun v hv => hE.flow.deriv s hs' v (hW v hv) z₂) hF h0 u ⟨h, by linarith⟩
  · have hδ : 0 ≤ s - u := by linarith
    let R : Phase →L[ℝ] Phase := (ContinuousLinearMap.fst ℝ Pos Pos).prod (-ContinuousLinearMap.snd ℝ Pos Pos)
    let a := fun v : ℝ => R (E.φ (s - v) s z₁)
    let b := fun v : ℝ => R (E.φ (s - v) s z₂)
    let A := fun v : ℝ => RepulsiveChaos.E E.f (s - v)
    have hW (v : ℝ) (hv : v ∈ Icc 0 (0 + (s - u))) : s - v ∈ paddedWindow E.T pad :=
      hwin _ ⟨by linarith [hv.2, hu.1], by linarith [hv.1, hs.2]⟩
    have hder (z : Phase) (v : ℝ) (hv : v ∈ Icc 0 (0 + (s - u))) :
        HasDerivAt (fun r => R (E.φ (s - r) s z))
          ((R (E.φ (s - v) s z)).2, A v (R (E.φ (s - v) s z)).1) v := by
      have hh := (hE.flow.deriv s hs' (s - v) (hW v hv) z).comp_const_sub s v
      simpa [R, A, Function.comp_def] using R.hasFDerivAt.comp_hasDerivAt v hh
    have hF (v : ℝ) (hv : v ∈ Icc 0 (0 + (s - u))) (x y : Pos) :
        ‖A v x - A v y‖ ≤ Cf * ‖x - y‖ := sp_E_lip E.T pad Cf cf E.f hE.data _ (hW v hv) x y
    have hnorm (x y : Phase) : ‖R x - R y‖ = ‖x - y‖ := by
      rw [← map_sub, Prod.norm_def, Prod.norm_def]
      simp [R, norm_sub_rev]
    have h0 : ‖a 0 - b 0‖ ≤ ‖z₁ - z₂‖ := by
      simp only [a, b, sub_zero, hE.flow.self s hs', hnorm, le_refl]
    have hg := sp_gron Cf (s - u) ‖z₁ - z₂‖ 0 a b A hδ (hder z₁) (hder z₂) hF h0
      (s - u) ⟨hδ, by linarith⟩
    rw [abs_of_nonpos (by linarith : u - s ≤ 0), neg_sub]
    simpa only [a, b, show s - (s - u) = u by ring, hnorm] using hg

theorem pth_work_flow {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (P : Prof)
    (Bs : ℕ → ℝ) (T pad Cf cf Λ : ℝ) (hN : 2 ≤ N) (h : F.Setup L.I.a P Bs T pad Cf cf N)
    (hok : L.Ok F Λ) (hz : F.E.Solution Z) (i : Fin N) (u : ℝ) (hu : u ∈ Icc F.α F.θ) :
    ‖F.path L.I.b (Z L.I.b) i u - F.path L.I.a (Z L.I.a) i u‖ ≤
      Real.exp (max 1 Cf) * dvv F L Z i := by
  obtain ⟨_, hhℓ, hℓτ, hτ⟩ := pth_regular_flow_scales hN L hok.level
  have ha : 0 ≤ L.I.a := h.ok.start.trans hok.start
  have hbθ := hok.suffix.trans hok.stop
  have hbT := hbθ.trans h.ok.stop
  have hb0 := ha.trans hok.order
  have hbα := hok.start.trans hok.order
  have huT : u ∈ Icc 0 F.E.T := ⟨h.ok.start.trans hu.1, hu.2.trans h.ok.stop⟩
  have hwin (v : ℝ) (hv : v ∈ Icc 0 F.E.T) : v ∈ paddedWindow F.E.T pad :=
    ⟨by linarith [hv.1, h.env.data.pad_pos], by linarith [hv.2, h.env.data.pad_pos]⟩
  have hdvv := step_dvv_ge F L Z pad Cf cf h.env hz ha hok.order hbT i false L.I.b
    ⟨hok.order, le_rfl⟩
  let z₁ := Z L.I.b i
  let z₂ := F.E.φ L.I.b L.I.a (Z L.I.a i)
  have hp := pth_step_dev_pos F L Z P Bs T pad Cf cf Λ hN h hok hz false i L.I.b ⟨hok.order, le_rfl⟩
  have hv : ‖z₁.2 - z₂.2‖ ≤ dvv F L Z i :=
    (norm_snd_le (L.I.dev F.E Z false L.I.b i)).trans hdvv
  have hphase : ‖z₁ - z₂‖ ≤ dvv F L Z i := by
    rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
    exact max_le (hp.trans (mul_le_of_le_one_left ((norm_nonneg _).trans hdvv)
      (hhℓ.trans (hℓτ.trans hτ)))) hv
  have hdiff : |u - L.I.b| ≤ 1 := by
    apply (abs_le.mpr ?_).trans (h.ok.length.trans hτ)
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hK : 0 ≤ max 1 Cf := zero_le_one.trans (le_max_left _ _)
  have hexp := Real.exp_le_exp.mpr (mul_le_of_le_one_right hK hdiff)
  have hprop := pth_work_phase_propagation F.E h.env L.I.b u ⟨hb0, hbT⟩ huT z₁ z₂
  have hcomp : F.E.φ u L.I.b z₂ = F.E.φ u L.I.a (Z L.I.a i) :=
    h.env.flow.comp u (hwin _ huT) L.I.b (hwin _ ⟨hb0, hbT⟩)
      L.I.a (hwin _ ⟨ha, hok.order.trans hbT⟩) _
  rw [hcomp] at hprop
  exact hprop.trans ((mul_le_mul hphase hexp (Real.exp_pos _).le
    ((norm_nonneg _).trans hphase)).trans_eq (mul_comm _ _))

theorem pth_work_flow_rel {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (P : Prof)
    (Bs : ℕ → ℝ) (T pad Cf cf Λ : ℝ) (hN : 2 ≤ N) (h : F.Setup L.I.a P Bs T pad Cf cf N)
    (hok : L.Ok F Λ) (hz : F.E.Solution Z) (i j : Fin N) (u : ℝ) (hu : u ∈ Icc F.α F.θ) :
    ‖F.rel L.I.b (Z L.I.b) i j u - F.rel L.I.a (Z L.I.a) i j u‖ ≤
      Real.exp (max 1 Cf) * (dvv F L Z i + dvv F L Z j) := by
  unfold Pred.rel
  rw [sub_sub_sub_comm, mul_add]
  exact (norm_sub_le _ _).trans (add_le_add
    (pth_work_flow F L Z P Bs T pad Cf cf Λ hN h hok hz i u hu)
    (pth_work_flow F L Z P Bs T pad Cf cf Λ hN h hok hz j u hu))

end ChaosF.Proofs
