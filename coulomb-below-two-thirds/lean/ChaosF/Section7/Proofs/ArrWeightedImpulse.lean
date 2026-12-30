module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.ArrWeightedUpdate
public import ChaosF.Section7.Proofs.ArrWeightedSum
public import ChaosF.Section7.Proofs.ArrWeightedReceiver
public import ChaosF.Section7.Proofs.ArrWeightedIntegral
public import ChaosF.Section7.Proofs.ArrWeightedNum

/-! # Concentration of the weighted maximal impulse for continuous receivers -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set

theorem arr_weighted_impulse (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf Cw : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → ∀ (s a b h r₀ : ℝ), 0 ≤ a → a ≤ b → b ≤ T → b - a ≤ h → s ∈ Icc a b → (N : ℝ)⁻¹ ≤ h → h ≤ 1 → charge N ≤ r₀ → r₀ ≤ 1 →
      ∀ (n : ℕ) (x : Fin n → ℝ → Pos) (w : Fin n → ℝ) (W₀ B : ℝ), (∀ r, Continuous (x r)) → (∀ r, 0 ≤ w r) → 0 ≤ B → ∑ r, w r ≤ W₀ → (∀ u ∈ Icc a b, ∀ y ≥ r₀, ∀ X : Pos, ∑ r ∈ Finset.univ.filter (fun r => ‖x r u - X‖ ≤ y), w r ≤ W₀ * y ^ 3 + B) →
        (∀ r, ∀ u ∈ Icc a b, ∀ u' ∈ Icc a b, ‖x r u - x r u'‖ ≤ Cw * logScale N ^ 2 * |u - u'|) → ∀ (J : Finset (Fin N)) (t : ℝ), 1 ≤ t →
          productLaw E.f s N {Z | C * logScale N ^ m * (W₀ * Real.sqrt (charge N * h) + Real.sqrt (t * (charge N * h ^ 2 * W₀ * (W₀ + B / r₀))) + t * (charge N * h * (W₀ + B / r₀ ^ 2))) <
            ∑ r, w r * sSup ((fun τ' => ‖∫ u in a..τ', ∑ l ∈ J, (charge N • outForce χ E.ζ (E.ε N) r₀ (x r u - (E.φ u s (Z l)).1) - ∫ ζ, charge N • outForce χ E.ζ (E.ε N) r₀ (x r u - (E.φ u s ζ).1) ∂(RepulsiveChaos.markLaw E.f s))‖) '' Icc a b)} ≤
          ENNReal.ofReal (2 * Real.exp (-t)) := by
  obtain ⟨A,hA,hrecv⟩ := arr_weighted_receiver χ hχ T pad Cf cf
  obtain ⟨C,hC,hint⟩ := arr_weighted_integral T pad Cf cf
  refine ⟨A + 1024*(Real.sqrt C + C), by positivity, 3, 2, ?_⟩
  intro E he hT N hN s a b h d ha hab hb hlen hs hq hh hqd hd₁ n x w W B hx hw hB ht hmass _ J t ht₁
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hq0 : 0 < charge N := inv_pos.mpr hn
  have hd := hq0.trans_le hqd
  have hh0 : 0 < h := hq0.trans_le hq
  have hW : 0 ≤ W := (Finset.sum_nonneg (fun i _ => hw i)).trans ht
  have hs₀ : s ∈ Icc 0 T := ⟨ha.trans hs.1,hs.2.trans hb⟩
  have hs' : s ∈ paddedWindow E.T pad :=
    ⟨by linarith [he.data.pad_pos,hs₀.1],by linarith [he.data.pad_pos,hs₀.2]⟩
  let μ := RepulsiveChaos.markLaw E.f s
  let ν := Measure.pi (fun _ : Fin N => μ)
  obtain ⟨hprob,hprod⟩ := dns_markLaw_facts he.data.toDensData s hs'
  have : IsProbabilityMeasure μ := hprob
  have hν : productLaw E.f s N = ν := hprod N
  let g := fun i (u : ℝ) (z : Phase) =>
    charge N • outForce χ E.ζ (E.ε N) d (x i u - (E.φ u s z).1)
  let F := fun i (Z : Config N) => sSup ((fun t => ‖arr_weighted_Z μ J (g i) a t Z‖) '' Icc a b)
  let S := fun Z => ∑ i, w i * F i Z
  let G := fun z : Phase => ∫ u in a..b, ∑ i, w i * (1 / (d + ‖x i u - (E.φ u s z).1‖)^2)
  have hL : 1 ≤ logScale N := eib_L_ge_one hN
  have hsum := arr_weighted_sum ν w hw ht
    (show 0 ≤ A * logScale N ^ 3 * Real.sqrt (charge N * h) by positivity)
    F (fun i => by
      have hfi := hrecv E he hT N hN s a b h d ha hab hb hlen hs hq hh hqd hd₁ (x i) (hx i) J
      dsimp only at hfi
      rw [hν] at hfi
      exact hfi)
  obtain ⟨hSm,hSb,hSy⟩ := hsum
  obtain ⟨hbound,hg,hvar⟩ := hint E he hT s hs₀ a b ha hab hb d hd hd₁ n x w W B hx hw hB ht hmass
  have hl := sub_nonneg.mpr hab
  let k := 64 * charge N
  have hk : 0 ≤ k := by unfold k; positivity
  let D := k * ((b-a)*(C*(W+B/d^2)))
  let V := k^2 * ((b-a)^2*(C*W*(W+B/d)))
  have hD : 0 ≤ D := by unfold D; positivity
  have hV : 0 ≤ V := by unfold V; positivity
  have hsq : Integrable (fun z => (k*G z)^2) μ := by
    simp_rw [mul_pow]
    exact hg.const_mul _
  have hsq' : (∫ z, (k*G z)^2 ∂μ) ≤ V := by
    simp_rw [mul_pow]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hvar (sq_nonneg k)
  have htail := arr_weighted_main_tail μ (fun z => k*G z) hD hV ht₁
    (fun z => ⟨mul_nonneg hk (hbound z).1,mul_le_mul_of_nonneg_left (hbound z).2 hk⟩)
    hsq hsq' N S hSm hSb (arr_weighted_update χ hχ T pad Cf cf E he hT N hN s a b d
      ha hab hb hs hd n x w hx hw J)
  rw [hν]
  refine le_trans (measure_mono ?_) htail
  intro Z hZ
  exact lt_of_le_of_lt (arr_weighted_num hN hA hC hl hlen hd hW hB ht₁ hSy) hZ

end ChaosF.Proofs
