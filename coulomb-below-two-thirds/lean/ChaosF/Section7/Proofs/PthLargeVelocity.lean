module

public import ChaosF.Section7.Proofs.PthWorkVelocity
public import ChaosF.Section6.Proofs.PairCap

/-! # Velocity control with the shift bound only for positive multipliers -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set
set_option backward.isDefEq.respectTransparency false

theorem pth_large_velocity {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (U : Fin N → ℝ → Pos) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf Λ : ℝ)
    (_hN : 2 ≤ N) (hsetup : ∀ back, F.Setup (L.I.from' back) P Bs T pad Cf cf N)
    (hok : L.Ok F Λ) (hP : P.Ok) (i j : Fin N)
    (hQ : 0 < mu F L Z false i j → ∃ Q' : ℝ → Pos, Continuous Q' ∧
      ∀ t ∈ Icc L.I.b L.T', HasDerivWithinAt (dzQ F L U (Z L.I.a) i j) (Q' t)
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
  · have hprof : F.P.Ok := (hsetup false).prof ▸ hP
    have hmu : 0 < mu F L Z false i j :=
      lt_of_le_of_ne (cap_mult_unit L.I.a (Z L.I.a) hprof i j).1 (Ne.symm (not_or.mp hb).2)
    obtain ⟨Q', hQcont, hQ'⟩ := hQ hmu
    have he : yv F L Z U back i j =
        (fun t => (F.dz s (Z s) i j t).1) + dzQ F L U (Z L.I.a) i j := by
      funext t
      simp [yv, ypos, hb, s]
    refine ⟨fun t => (F.dz s (Z s) i j t).2 + Q' t, (hc.mono hsub).add hQcont.continuousOn,
      fun t ht => ?_⟩
    obtain ⟨htd, htv⟩ := hv t (hsub ht)
    obtain ⟨hQd, hQb⟩ := hQ' t ht
    refine ⟨he ▸ htd.hasDerivWithinAt.add hQd, ?_⟩
    have hn := norm_add_le ((F.dz s (Z s) i j t).2 - (F.rel s (Z s) i j F.α).2) (Q' t)
    rw [sub_add_eq_add_sub] at hn
    exact hn.trans (by linarith [htv.trans hsmall])

end ChaosF.Proofs
