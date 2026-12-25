module

public import ChaosF.Section7.Proofs.SignedIncrRestoreProbePerturb
public import ChaosF.Section7.Proofs.SignedIncrRestoreSuffixGeometry
public import ChaosF.Section7.Proofs.SignedIncrQMeasurable

@[expose] public section
namespace ChaosF.Proofs
open Set Metric MeasureTheory S6 S7

/-- The translated rows use the coarse bound; no such bound is
needed where the branch coefficient is zero. -/
theorem hat_tests_guarded_probe_shift (Cf : ℝ) (hCf : 0 ≤ Cf) :
    ∃ K : ℝ, 0 < K ∧ ∀ {F : Pred} {N n : ℕ} (L : Restart N) (χ : ℝ → ℝ)
      (P : Prof) (Bs : ℕ → ℝ) (T pad cf : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
      {Λ : ℝ} (hL : L.Ok F Λ) (hOut : L.Outer)
      (hτ : 0 < scTau N) (hτs : scTau N ≤ min 1 (pad/2))
      (hR : 0 < scRf N) (hRτ : scRf N ≤ scTau N)
      (hsmall : 2*K*scTau N*T0 L ≤ scRf N)
      (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2)
      (Zh : Config N) (M : Fin n → Fin N × Fin N) (ξ : Fin N → Pos)
      (p : Fin n → Prop) [DecidablePred p]
      (u : {e // ¬p e} → Pos) (v : Fin n → Pos)
      (Q : {e // p e} → Finset (Fin n)) (t : {e // p e} → ℝ)
      (ht : ∀ e, t e ∈ Icc L.I.b L.T') (a : {e // p e} → ℝ)
      (ha : ∀ e, |a e| ≤ 1)
      (hrow : ∀ e : {e // p e}, a e ≠ 0 → let i := (M e).1; let j := (M e).2
        (4320*max 0 (Bs 1)) *
          (∑ k ∈ (Finset.univ.erase i).erase j,
            (F.Bw L.I.a Zh (Icc L.I.b L.T') i k+F.Bw L.I.a Zh (Icc L.I.b L.T') j k)) ≤ 1/4),
      let Z (e : {e // p e}) (X : {e // p e} × Fin 3 → ℝ) :=
        shift Zh (freeze M (Q e) e (glue M ξ (probeAssemble p (probeUnflat X) u v)))
      let q (X : {e // p e} × Fin 3 → ℝ) (k : {e // p e} × Fin 3) :=
        -(scRf N)⁻¹ * a k.1 * (Qhat F L χ Zh (Z k.1 X) (M k.1).1 (M k.1).2 (t k.1)).ofLp k.2
      Measurable q ∧ ∀ X, (∀ e, ‖probeUnflat X e‖ ≤ 1) →
        ∀ Y, (∀ e, ‖probeUnflat Y e‖ ≤ 1) → ‖q X-q Y‖ ≤ ‖X-Y‖/4 := by
  obtain ⟨K,hK,hgeom⟩ := signed_restore_suffix_geometry Cf hCf
  refine ⟨K,hK,?_⟩
  intro F N n L χ P Bs T pad cf h Λ hL hOut hτ hτs hR hRτ hsmall hexp Zh M ξ p _ u v Q t ht a ha hrow
  let η (e : {e // p e}) (X : {e // p e} × Fin 3 → ℝ) :=
    freeze M (Q e) e (glue M ξ (probeAssemble p (probeUnflat X) u v))
  let V (e : {e // p e}) (X : {e // p e} × Fin 3 → ℝ) :=
    Qhat F L χ Zh (shift Zh (η e X)) (M e).1 (M e).2 (t e)
  constructor
  · apply measurable_pi_iff.mpr
    rintro ⟨e,k⟩
    obtain ⟨U,hU,hUe⟩ := signed_incr_qhat_measurable L χ Zh P Bs T pad Cf cf h hL (M e).1 (M e).2
    have hP : Measurable (probeUnflat (ι := {e // p e})) := by
      apply measurable_pi_iff.mpr
      intro i
      exact (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun k => measurable_pi_apply (i,k))
    have hZ : Measurable (fun X => shift Zh (η e X)) :=
      (measurable_frozen_shift M Zh ξ (Q e) e).comp ((probe_assemble_meas p u v).comp hP)
    have hV : Measurable (V e) := by
      have he : V e = fun X => U (shift Zh (η e X),t e) := by
        funext X
        exact (hUe _ _ (ht e)).symm
      rw [he]
      exact hU.comp (hZ.prodMk measurable_const)
    exact measurable_const.mul ((PiLp.continuous_apply 2 _ k).measurable.comp hV)
  · intro X hx Y hy
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    rintro ⟨e,k⟩
    let R := scRf N
    let d := ‖X-Y‖
    let S := ∑ j ∈ (Finset.univ.erase (M e).1).erase (M e).2,
      (F.Bw L.I.a Zh (Icc L.I.b L.T') (M e).1 j+F.Bw L.I.a Zh (Icc L.I.b L.T') (M e).2 j)
    by_cases ha₀ : a e = 0
    · change ‖-R⁻¹*a e*(V e X).ofLp k-(-R⁻¹*a e*(V e Y).ofLp k)‖ ≤ d/4
      simp only [ha₀, mul_zero, zero_mul, sub_self, norm_zero]
      positivity
    have ho (l : Fin N) := signed_restore_probe_offsets Zh M ξ p u v (Q e) e X Y hx hy hR l
    have hv : ‖V e X-V e Y‖ ≤ (2160*max 0 (Bs 1))*R*(2*d)*S :=
      hgeom L χ P Bs T pad cf h hL hOut hτ hτs hR hRτ hsmall hexp Zh (η e X) (η e Y)
        (fun l => (ho l).1) (fun l => (ho l).2.1) (2*d) (by positivity) (fun l => (ho l).2.2)
        (M e).1 (M e).2 (t e) (ht e)
    change ‖-R⁻¹*a e*(V e X).ofLp k-(-R⁻¹*a e*(V e Y).ofLp k)‖ ≤ d/4
    rw [←mul_sub,←PiLp.sub_apply,norm_mul,norm_mul,norm_neg,Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
      Real.norm_eq_abs (a e)]
    calc
      _ ≤ R⁻¹*1*‖V e X-V e Y‖ := mul_le_mul (mul_le_mul_of_nonneg_left (ha e) (by positivity))
        (PiLp.norm_apply_le _ _) (norm_nonneg _) (by positivity)
      _ ≤ R⁻¹*1*((2160*max 0 (Bs 1))*R*(2*d)*S) := mul_le_mul_of_nonneg_left hv (by positivity)
      _ = ((4320*max 0 (Bs 1))*S)*d := by dsimp only [R]; field_simp [hR.ne']; ring
      _ ≤ (1/4)*d := mul_le_mul_of_nonneg_right (hrow e ha₀) (norm_nonneg _)
      _ = d/4 := by ring

end ChaosF.Proofs
