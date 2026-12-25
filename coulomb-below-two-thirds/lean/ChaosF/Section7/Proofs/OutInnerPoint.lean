module

public import ChaosF.Section7.Proofs.OutInnerNear
public import ChaosF.Section7.Proofs.OutInnerFar
public import ChaosF.Section4.Proofs.SquarePointwise
public import ChaosF.Section4.Proofs.InlA
public import ChaosF.Section4.Proofs.ContactPriceRestrict

/-! # Pointwise deviation bound on a retained inner-step list -/

@[expose] public section

namespace ChaosF.Proofs

open Set

/-- The reference impulse and exterior row bounds control the smooth part of
the deviation. The inner part is paid by the prices at distance at most (d). -/
theorem out_inner_point (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (pad Cf cf : ℝ)
    (hCf : 0 < Cf) :
    ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N →
      ∀ (I : Step N) (E : Env), E.Good pad Cf cf → I.Inner → I.InTime E.T →
      ∀ Z : ℝ → Config N, E.Solution Z → ∀ (back : Bool) (S S' : Finset (Fin N)), S' ⊆ S →
      ∀ (Λ L δ : ℝ) (m : ℕ), 0 ≤ Λ → 0 ≤ L → 0 ≤ δ → δ ≤ I.d / 8 →
      I.IsContactList E Z δ Λ m S → I.IsContactList E Z δ L m S' →
      I.Prices E back L S' (Z (I.from' back)) →
      (∀ i ∈ S', ∀ j ∈ S', i ≠ j → ∀ u ∈ Icc I.a I.b,
        ‖((Z u i).1 - (Z u j).1) - ((I.ref E Z back u i).1 - (I.ref E Z back u j).1)‖ ≤
          max (E.ε N) ‖(I.ref E Z back u i).1 - (I.ref E Z back u j).1‖ / 2) →
      ∀ i ∈ S', I.miss E Z (outForce χ E.ζ (E.ε N) I.d) back S i ≤
        I.h * (charge N / I.d ^ 2 + I.h) →
      ∀ u ∈ Icc I.a I.b, ‖impulseVec I.h (I.from' back) u
        (fun v => outRow (outForce χ E.ζ (E.ε N) I.d) E.f v
          (I.ref E Z back v) Finset.univ i)‖ ≤ L * (I.h * a0 I.d N) →
      ‖I.dev E Z back u i‖ ≤ (K * (1 + Λ + L)) *
        (I.h * (I.h + a0 I.d N) + ∑ j ∈ (S'.erase i).filter
          (fun j => I.pr E back (Z (I.from' back) i) (Z (I.from' back) j) ≤ I.d),
            I.pb E back (Z (I.from' back) i) (Z (I.from' back) j)) := by
  classical
  obtain ⟨Cs, hCs, hsec⟩ := inl_secant χ hχ
  obtain ⟨Nc, hcore⟩ := miss_core_small
  obtain ⟨Nd, hdwell⟩ := ratio_pair_dwell pad Cf cf hCf
  refine ⟨129 + Cs, by positivity, max Nc Nd, ?_⟩
  intro N hN hN2 I E hE hI ht Z hZ back S S' hsub Λ L δ m hΛ hL hδ0 hδ hlist hlist' hprices
    hrelative i hi hmiss u hu hExt
  have hscale : I.Scales := Or.inl hI
  obtain ⟨hh, _, hd, _, _⟩ := miss_step_scales I hN2 hscale
  have hε : 0 < E.ε N := by unfold Env.ε coreRadius; positivity
  have hεd : E.ε N ≤ I.d / 16 := hcore N (le_trans (le_max_left _ _) hN) hN2 E.β hE.beta I hscale
  have hδ' : 2 * δ ≤ I.d / 4 := by linarith
  have hfar := out_inner_far I E hE ht hN2 hh hd hε χ hχ Z hZ back S Λ δ Cs m hlist hδ' hδ0 hΛ hCs
    (hsec I E pad Cf cf hE ht hε hd (by linarith) Z hZ back δ hδ') i (hsub hi) hmiss
  have hnear := out_inner_near I E hE ht Z hZ χ hχ hε hd hεd (ratio_d_le_near I hN2 hscale)
    S' L δ m hlist' hδ back (fun i hi j hj hij _ => hrelative i hi j hj hij)
    (fun i hi j hj => (hdwell N (le_trans (le_max_right _ _) hN) hN2 I hscale E hE ht back
      (Z (I.from' back) i) (Z (I.from' back) j) (hprices.speed i hi) (hprices.speed j hj)).1) i hi
  let P := ∑ j ∈ (S'.erase i).filter
    (fun j => I.pr E back (Z (I.from' back) i) (Z (I.from' back) j) ≤ I.d),
      I.pb E back (Z (I.from' back) i) (Z (I.from' back) j)
  have ha : 0 ≤ a0 I.d N := by unfold a0 scD likelihoodScale charge; positivity
  have hbase : 0 ≤ I.h * (I.h + a0 I.d N) := by positivity
  have hP : 0 ≤ P := Finset.sum_nonneg fun j _ =>
    (contact_price_positive I E hE ht hN2 hh back (Z (I.from' back) i) (Z (I.from' back) j)).2.2
  have hcoeff₁ : L + (1 + Cs * Λ) ≤ (129 + Cs) * (1 + Λ + L) := by
    nlinarith [mul_nonneg hCs.le hL]
  have hcoeff₂ : (128 : ℝ) ≤ (129 + Cs) * (1 + Λ + L) := by
    nlinarith [mul_nonneg hCs.le hL, mul_nonneg hCs.le hΛ]
  have hclose := square_pointwise I E hE ht hN2 hh χ hχ hd hε Z hZ back u hu i
  rw [← Finset.mul_sum] at hnear
  calc
    _ ≤ L * (I.h * a0 I.d N) + 128 * P + (1 + Cs * Λ) * (I.h * (I.h + a0 I.d N)) :=
      hclose.trans (add_le_add (add_le_add hExt hnear) hfar)
    _ ≤ (L + (1 + Cs * Λ)) * (I.h * (I.h + a0 I.d N)) + 128 * P := by
      have hbase' := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hh.le : a0 I.d N ≤ _) hh.le
      have hfirst := mul_le_mul_of_nonneg_left hbase' hL
      linarith only [hfirst]
    _ ≤ _ := by
      change _ ≤ ((129 + Cs) * (1 + Λ + L)) * (I.h * (I.h + a0 I.d N) + P)
      rw [mul_add ((129 + Cs) * (1 + Λ + L))]
      exact add_le_add (mul_le_mul_of_nonneg_right hcoeff₁ hbase)
        (mul_le_mul_of_nonneg_right hcoeff₂ hP)

end ChaosF.Proofs
