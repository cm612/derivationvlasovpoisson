module

public import ChaosF.Section7.OuterDefs
public import ChaosF.Section4.Proofs.ContactExteriorList
public import ChaosF.Section4.Proofs.MissPath
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Exterior displacement on a longer step -/

@[expose] public section

namespace ChaosF.Proofs

open Set S7

private lemma out_long_ext_log {N : ℕ} (hN : 2 ≤ N) : 0 ≤ logScale N := by
  unfold logScale RepulsiveChaos.logScale
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  exact Real.log_nonneg (by linarith)

/-- The sharp reference impulse at a target and its omitted-source bound
control the target's exterior displacement in either time direction. -/
theorem out_long_ext_disp (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf Cl c₀ : ℝ)
    (hc₀ : 0 < c₀) (ml m₁ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.Scales → I.d = scd1 N → I.InTime T →
      ∀ Z : ℝ → Config N, E.Solution Z → ∀ S₁ : Finset (Fin N),
        I.IsContactList E Z ((N : ℝ) ^ (-c₀) * I.d) (Cl * logScale N ^ ml) m₁ S₁ → ∀ back,
        ∀ i ∈ S₁,
          (∀ t ∈ Icc I.a I.b, ‖impulseVec I.h (I.from' back) t
            (fun u => outRow (outForce χ E.ζ (E.ε N) I.d) E.f u
              (I.ref E Z back u) Finset.univ i)‖ ≤ Cl * logScale N ^ ml * (I.h * a0 I.d N)) →
          I.miss E Z (outForce χ E.ζ (E.ε N) I.d) back S₁ i ≤
            Cl * logScale N ^ ml * (I.h * (charge N / I.d ^ 2 + I.h)) →
          ∀ t ∈ Icc I.a I.b, ‖extDisp E I χ back Z t i‖ ≤
            C * logScale N ^ m * (I.h ^ 2 * (I.h + a0 I.d N)) := by
  obtain ⟨Cs, hCs, hsec⟩ := square_exterior_secant χ hχ
  obtain ⟨N₀, hcore⟩ := miss_core_small
  refine ⟨(1 + |Cl|) * (2 + 4 * Cs), by positivity, ml, N₀, ?_⟩
  intro E hE hET N hN hN2 I hI _ ht Z hZ S hlist back i hi hExt hMiss t hti
  have htime : I.InTime E.T := hET ▸ ht
  obtain ⟨hh, _, hd, _, _⟩ := miss_step_scales I hN2 hI
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have he : 0 < E.ε N := by unfold Env.ε coreRadius; positivity
  have hεd : E.ε N ≤ I.d / 16 := hcore N hN hN2 E.β hE.beta I hI
  let δ := (N : ℝ) ^ (-c₀) * I.d
  let Λ := Cl * logScale N ^ ml
  let qd := charge N / I.d ^ 2
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hδd : δ ≤ I.d :=
    mul_le_of_le_one_left hd.le (Real.rpow_le_one_of_one_le_of_nonpos hn (neg_nonpos.mpr hc₀.le))
  have hqd : 0 ≤ qd := by unfold qd charge; positivity
  have hqa : qd ≤ a0 I.d N := by
    unfold a0
    exact le_add_of_nonneg_left (by unfold scD likelihoodScale; positivity)
  have hΛ : 0 ≤ Λ := by
    have hb := (hlist.ball t hti 0).1
    exact (Nat.cast_nonneg _).trans hb
  have hL := out_long_ext_log hN2
  have hA : 0 ≤ a0 I.d N := hqd.trans hqa
  have hratio : δ * (charge N / I.d ^ 3) ≤ qd := by
    calc
      _ ≤ I.d * (charge N / I.d ^ 3) :=
        mul_le_mul_of_nonneg_right hδd (by unfold charge; positivity)
      _ = qd := by dsimp [qd]; field_simp
  have hrow : 4 * Cs * I.h * δ * Λ * (charge N / I.d ^ 3) ≤
      4 * Cs * I.h * Λ * qd := by
    calc
      _ = (4 * Cs * I.h * Λ) * (δ * (charge N / I.d ^ 3)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hratio (by positivity)
  have hbd := contact_exterior_displacement_bound I E Z hE hZ htime hN2 hh hd he χ hχ
    Cs hCs (hsec E.ζ hE.cut _ _ he hd hεd) S Λ δ hδ m₁ hlist back i hi
    (Λ * (I.h * a0 I.d N)) (Λ * (I.h * (qd + I.h))) hExt hMiss t hti
  change ‖extDisp E I χ back Z t i‖ ≤ _ at hbd
  have hC : Cl ≤ 1 + |Cl| := by linarith [le_abs_self Cl]
  calc
    _ ≤ I.h * (Λ * (I.h * a0 I.d N) + 4 * Cs * I.h * Λ * qd +
        Λ * (I.h * (qd + I.h))) :=
      hbd.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hrow) le_rfl) hh.le)
    _ ≤ I.h * (Λ * (I.h * (I.h + a0 I.d N)) + 4 * Cs * I.h * Λ * (I.h + a0 I.d N) +
        Λ * (I.h * (I.h + a0 I.d N))) := by
      apply mul_le_mul_of_nonneg_left _ hh.le
      have hadd : a0 I.d N ≤ I.h + a0 I.d N := le_add_of_nonneg_left hh.le
      exact add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hadd hh.le) hΛ)
          (mul_le_mul_of_nonneg_left (hqa.trans hadd) (by positivity)))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hh.le) hΛ)
    _ = Cl * ((2 + 4 * Cs) * logScale N ^ ml * (I.h ^ 2 * (I.h + a0 I.d N))) := by
      dsimp [Λ]
      ring
    _ ≤ (1 + |Cl|) * ((2 + 4 * Cs) * logScale N ^ ml * (I.h ^ 2 * (I.h + a0 I.d N))) :=
      mul_le_mul_of_nonneg_right hC (by positivity)
    _ = _ := by ring

end ChaosF.Proofs
