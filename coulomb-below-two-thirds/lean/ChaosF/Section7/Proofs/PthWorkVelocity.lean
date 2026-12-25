module

public import ChaosF.Section7.RestartDefs
public import ChaosF.Section6.Proofs.PairCapFast

/-! # Velocity control for the predictor paths used in the work comparison -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set
set_option backward.isDefEq.respectTransparency false

lemma pth_work_unshifted_velocity {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (P : Prof)
    (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (i j : Fin N) :
    ContinuousOn (fun t => (F.dz s Z i j t).2) (Icc s F.θ) ∧
      ∀ t ∈ Icc s F.θ, HasDerivAt (fun u => (F.dz s Z i j u).1) (F.dz s Z i j t).2 t ∧
        ‖(F.dz s Z i j t).2 - (F.rel s Z i j F.α).2‖ ≤ 2 * Cf * scTau N + 2 * (scRf N / scTau N) := by
  have hpc (i j : Fin N) : ContinuousOn (fun t => (F.pred s Z i j t).2) (Icc s F.θ) := by
    have hp := h.env.data.pad_pos
    have hpath : ContinuousOn (fun t => (F.path s Z i t).2) (Icc s F.θ) :=
      (pi_path_cont s Z pad Cf cf h.env ⟨h.ok.start.trans h.mem.1, h.mem.2.trans h.ok.stop⟩
        (h.ok.start.trans h.mem.1) h.ok.stop i).snd
    have hcorr : ContinuousOn (fun t => (F.corr s Z i j t).2) (Icc s F.θ) := by
      intro t ht
      exact (cap_corr_deriv s Z P Bs T pad Cf cf h i j t
        ⟨by linarith [h.ok.start, h.mem.1, ht.1], by linarith [h.ok.stop, ht.2]⟩).2.continuousAt.continuousWithinAt
    exact hpath.add ((show ContinuousOn (fun _ : ℝ => (F.den s Z i j)⁻¹) (Icc s F.θ) from
      continuousOn_const).smul hcorr)
  refine ⟨(hpc i j).sub (hpc j i), fun t ht => ⟨?_, ?_⟩⟩
  · exact (cap_pred_deriv s Z P Bs T pad Cf cf h i j t ht).sub
      (cap_pred_deriv s Z P Bs T pad Cf cf h j i t ht)
  · refine (norm_sub_le_norm_sub_add_norm_sub _ (F.rel s Z i j t).2 _).trans ?_
    have hpred := (cap_pred_rel_errors s Z P Bs T pad Cf cf h i j t ht).2
    have hrel := cap_rel_vel_bound s Z P Bs T pad Cf cf h i j t ⟨h.mem.1.trans ht.1, ht.2⟩
    linarith

theorem pth_work_velocity {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (U : Fin N → ℝ → Pos) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf Λ : ℝ)
    (_hN : 2 ≤ N) (hsetup : ∀ back, F.Setup (L.I.from' back) P Bs T pad Cf cf N)
    (hok : L.Ok F Λ) (i j : Fin N) (_hactive : Active F L Z i j)
    (Q' : ℝ → Pos) (hQcont : Continuous Q')
    (hQ : ∀ t ∈ Icc L.I.b L.T', HasDerivWithinAt (dzQ F L U (Z L.I.a) i j) (Q' t)
      (Icc L.I.b L.T') t ∧ ‖Q' t‖ ≤ scBf N / 32)
    (hsmall : 2 * Cf * scTau N + 2 * (scRf N / scTau N) ≤ scBf N / 32) :
    ∀ back, let s := L.I.from' back
      ∃ V : ℝ → Pos, ContinuousOn V (Icc L.I.b L.T') ∧
        ∀ t ∈ Icc L.I.b L.T', HasDerivWithinAt (yv F L Z U back i j) (V t) (Icc L.I.b L.T') t ∧
          ‖V t - (F.rel s (Z s) i j F.α).2‖ ≤ scBf N / 16 := by
  intro back s
  have hs : s ≤ L.I.b := by cases back <;> simp [s, Step.from', hok.order]
  have hsub : Icc L.I.b L.T' ⊆ Icc s F.θ := Icc_subset_Icc hs hok.stop
  obtain ⟨hc, hv⟩ := pth_work_unshifted_velocity s (Z s) P Bs T pad Cf cf (hsetup back) i j
  by_cases hb : back = true ∨ F.mult L.I.a (Z L.I.a) i j = 0
  · have he : yv F L Z U back i j = fun t => (F.dz s (Z s) i j t).1 := by
      funext t
      simp [yv, ypos, hb, s]
    refine ⟨fun t => (F.dz s (Z s) i j t).2, hc.mono hsub, fun t ht => ?_⟩
    obtain ⟨htd, htv⟩ := hv t (hsub ht)
    rw [he]
    exact ⟨htd.hasDerivWithinAt, by linarith [htv.trans hsmall, show 0 ≤ scBf N by unfold scBf powScale; positivity]⟩
  · have he : yv F L Z U back i j =
        (fun t => (F.dz s (Z s) i j t).1) + dzQ F L U (Z L.I.a) i j := by
      funext t
      simp [yv, ypos, hb, s]
    refine ⟨fun t => (F.dz s (Z s) i j t).2 + Q' t, (hc.mono hsub).add hQcont.continuousOn,
      fun t ht => ?_⟩
    obtain ⟨htd, htv⟩ := hv t (hsub ht)
    obtain ⟨hQd, hQb⟩ := hQ t ht
    refine ⟨he ▸ htd.hasDerivWithinAt.add hQd, ?_⟩
    have hn := norm_add_le ((F.dz s (Z s) i j t).2 - (F.rel s (Z s) i j F.α).2) (Q' t)
    rw [sub_add_eq_add_sub] at hn
    exact hn.trans (by linarith [htv.trans hsmall])

end ChaosF.Proofs
