module

public import ChaosF.Section7.RestartDefs
public import ChaosF.Section4.Proofs.PointwiseDev
public import ChaosF.Section6.Proofs.NotCandidate

@[expose] public section

namespace ChaosF.Proofs
open Set S6 S7

private theorem pth_ref_position {N : ℕ} (F : Pred) (I : Step N) (Z : ℝ → Config N)
    {pad Cf cf : ℝ} (hE : F.E.Good pad Cf cf) (hsol : F.E.Solution Z)
    (ht : I.InTime F.E.T) (b : Bool) (i : Fin N) (A : ℝ)
    (hA : ∀ u ∈ Icc I.a I.b, ‖(Z u i).2 - (I.ref F.E Z b u i).2‖ ≤ A) :
    ∀ u ∈ Icc I.a I.b, ‖(Z u i).1 - (I.ref F.E Z b u i).1‖ ≤ A * I.h := by
  have hs : I.from' b ∈ Icc I.a I.b := by cases b <;> simp [Step.from', ht.order]
  have hA₀ := (norm_nonneg _).trans (hA _ hs)
  obtain ⟨hX, _, hX₀, _⟩ := pointwise_step_derivatives hE I ht Z hsol b i
  intro u hu
  have hv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun v hv => (hX v hv).hasDerivWithinAt) hA (convex_Icc _ _) hs hu
  change (Z (I.from' b) i).1 - (I.ref F.E Z b (I.from' b) i).1 = 0 at hX₀
  rw [hX₀, sub_zero, Real.norm_eq_abs] at hv
  exact hv.trans (mul_le_mul_of_nonneg_left
    (abs_le.mpr ⟨by linarith [hu.1, hs.2, ht.length], by linarith [hu.2, hs.1, ht.length]⟩) hA₀)

/-- A velocity bound relative to one launch controls the full deviation from both launches. -/
theorem pth_ref_velocity {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (pad Cf cf : ℝ) (hE : F.E.Good pad Cf cf) (hsol : F.E.Solution Z)
    (ht : L.I.InTime F.E.T) (hh : 0 < L.I.h) (h₁ : L.I.h ≤ 1) (b : Bool) (i : Fin N) (A : ℝ)
    (hA : ∀ u ∈ Icc L.I.a L.I.b, ‖(Z u i).2 - (L.I.ref F.E Z b u i).2‖ ≤ A) :
    dvv F L Z i ≤ (1 + Real.exp (max 1 Cf)) * A := by
  have hs (b' : Bool) : L.I.from' b' ∈ Icc L.I.a L.I.b := by
    cases b' <;> simp [Step.from', ht.order]
  have hA₀ := (norm_nonneg _).trans (hA _ (hs b))
  have htime {v : ℝ} (hv : v ∈ Icc L.I.a L.I.b) : v ∈ Icc 0 F.E.T :=
    ⟨ht.start.trans hv.1, hv.2.trans ht.stop⟩
  have hwin {v : ℝ} (hv : v ∈ Icc L.I.a L.I.b) : v ∈ paddedWindow F.E.T pad := by
    have hw := htime hv
    exact ⟨by linarith [hw.1, hE.data.pad_pos], by linarith [hw.2, hE.data.pad_pos]⟩
  let B := (1 + Real.exp (max 1 Cf)) * A
  have hV (b' : Bool) (u : ℝ) (hu : u ∈ Icc L.I.a L.I.b) :
      ‖(Z u i).2 - (L.I.ref F.E Z b' u i).2‖ ≤ B := by
    let s := L.I.from' b'
    let z := L.I.ref F.E Z b s i
    have hlaunch : ‖Z s i - z‖ ≤ A := by
      rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
      exact max_le ((pth_ref_position F L.I Z hE hsol ht b i A hA s (hs b')).trans
        (mul_le_of_le_one_right hA₀ h₁)) (hA s (hs b'))
    have hu' : |u - s| ≤ 1 := by
      refine (abs_le.mpr ⟨?_, ?_⟩ : |u - s| ≤ L.I.h).trans h₁
      · linarith [hu.1, (hs b').2, ht.length]
      · linarith [hu.2, (hs b').1, ht.length]
    have he := nc_phase_propagation F.E.T pad Cf cf F.E hE rfl s u
      (htime (hs b')) (htime hu) (Z s i) z
    have hcomp : F.E.φ u s z = L.I.ref F.E Z b u i :=
      hE.flow.comp u (hwin hu) s (hwin (hs b')) _ (hwin (hs b)) _
    rw [hcomp] at he
    have hK : 0 ≤ max 1 Cf := zero_le_one.trans (le_max_left _ _)
    have hexp : Real.exp (max 1 Cf * |u - s|) ≤ Real.exp (max 1 Cf) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_of_le_one_right hK hu'
    have hdiff : ‖L.I.ref F.E Z b' u i - L.I.ref F.E Z b u i‖ ≤ A * Real.exp (max 1 Cf) :=
      he.trans (mul_le_mul hlaunch hexp (Real.exp_pos _).le hA₀)
    calc
      _ ≤ ‖(Z u i).2 - (L.I.ref F.E Z b u i).2‖ +
          ‖(L.I.ref F.E Z b u i).2 - (L.I.ref F.E Z b' u i).2‖ := by
        simpa only [dist_eq_norm] using
          dist_triangle (Z u i).2 (L.I.ref F.E Z b u i).2 (L.I.ref F.E Z b' u i).2
      _ ≤ A + A * Real.exp (max 1 Cf) := by
        apply add_le_add (hA u hu)
        rw [norm_sub_rev]
        exact (norm_snd_le (L.I.ref F.E Z b' u i - L.I.ref F.E Z b u i)).trans hdiff
      _ = B := by unfold B; ring
  unfold dvv
  apply csSup_le
  · exact ⟨_, ⟨(b, L.I.from' b), hs b, rfl⟩⟩
  · rintro _ ⟨⟨b', u⟩, hu, rfl⟩
    have hp := pth_ref_position F L.I Z hE hsol ht b' i B (hV b') u hu
    change ‖L.I.dev F.E Z b' u i‖ ≤ B
    rw [Step.dev, Prod.norm_def]
    apply max_le _ (hV b' u hu)
    change ‖L.I.h⁻¹ • ((Z u i).1 - (L.I.ref F.E Z b' u i).1)‖ ≤ B
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hh.le), ← div_eq_inv_mul]
    exact (div_le_iff₀ hh).mpr hp

end ChaosF.Proofs
