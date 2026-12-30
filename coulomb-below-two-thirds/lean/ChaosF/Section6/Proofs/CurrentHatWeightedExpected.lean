module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.ArrWeightedRowAll
public import ChaosF.Section7.Proofs.ArrWeightedIncrements
public import ChaosF.Section7.Proofs.ArrWeightedContinuous
public import ChaosF.Section7.Proofs.SignedDensityMoment

/-! # Expected maximal centered impulse of a single receiver -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set ChaosF.S7
open scoped ENNReal

theorem current_hat_weighted_expected (T pad Cf cf Cμ : ℝ) (hCμ : 0<Cμ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {χ ζ : ℝ → ℝ}, RadialCutoff χ → Cutoff ζ →
        ∀ {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase},
        BaseData T pad Cf cf f → ReferenceFlow T pad f φ →
        ∀ {ε d q : ℝ}, 0 < ε → 0 < d → d ≤ 1 → 0 ≤ q →
        ∀ {a c e : ℝ}, a ∈ paddedWindow T pad → c ∈ paddedWindow T pad →
          e ∈ paddedWindow T pad → c ≤ e → e-c ≤ 1 →
          ∀ x : ℝ → Pos, Continuous x →
          ∀ (N : ℕ) (J : Finset (Fin N)) (k : ℕ),
          ∀ (μ : Measure Phase) [IsProbabilityMeasure μ],
          μ ≤ ENNReal.ofReal Cμ • RepulsiveChaos.markLaw f a →
          let g := fun u (z : Phase) => q • outForce χ ζ ε d (x u - (φ u a z).1)
          ∃ G : Config N → ℝ, Integrable G (Measure.pi fun _ : Fin N=>μ) ∧
            (∀ Z t, t ∈ Icc c e → ‖arr_weighted_Z μ J g c t Z‖ ≤ G Z) ∧
            (∫ Z, G Z ∂(Measure.pi fun _ : Fin N=>μ)) ≤
              (k+1 : ℝ) * Real.sqrt (((N:ℝ) * C * q^2 * (1+|Real.log d|)^3) * (e-c)) +
                (2 * N * (q * (16 / d^2))) * ((e-c)/2^k) := by
  obtain ⟨C,hC,hrow⟩ := arr_weighted_row_all T pad Cf cf
  refine ⟨Cμ*C,mul_pos hCμ hC,?_⟩
  intro χ ζ hχ hζ f φ hf hφ ε d q hε hd hd₁ hq a c e ha hc he hce hlen x hx N J k μ hprob hμ g
  obtain ⟨g',hgm,hcap,hagree⟩ :=
    arr_weighted_source_clamped hφ hχ hζ hε hd hq ha hc he hce x hx
  have heq (u : ℝ) (hu : u ∈ Icc c e) (z : Phase) : g' u z = g u z :=
    hagree u hu z
  let μ₀ := RepulsiveChaos.markLaw f a
  have : IsProbabilityMeasure μ₀ := (dns_markLaw_facts hf.toDensData a ha).1
  let ν := Measure.pi fun _ : Fin N => μ
  let M := q * (16 / d^2)
  let V := (N:ℝ) * (Cμ*C) * q^2 * (1+|Real.log d|)^3
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  let F := arr_weighted_Z μ J g' c
  obtain ⟨hFm,hFinc⟩ := arr_weighted_increments μ J g' hgm hce hM (fun t _ => hcap t)
  have hwindow : Icc c e ⊆ paddedWindow T pad := fun _ ht => ordConnected_Ioo.out hc he ht
  have hFintegral (u : ℝ) (hu : u ∈ Icc c e) (v : ℝ) (hv : v ∈ Icc u e) :
      (∫ Z, ‖F v Z - F u Z‖^2 ∂ν) ≤ V * (v-u) := by
    have hv' : v ∈ Icc c e := ⟨hu.1.trans hv.1,hv.2⟩
    have huv : v-u ≤ 1 := by linarith [hu.1,hv.2]
    have hUI (z : Phase) : arr_weighted_ui g' u v z = ∫ t in u..v, g t z := by
      unfold arr_weighted_ui
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hv.1] at ht
      exact heq t ⟨hu.1.trans ht.1,ht.2.trans hv.2⟩ z
    have hinc := (hFinc u hu v hv).2
    simp_rw [hUI] at hinc
    have hI : Integrable (fun z => ‖∫ t in u..v, g t z‖^2) μ₀ := by
      have hh := (arr_weighted_ui_mem g' μ₀ hgm hv.1 (fun t _=>hcap t)).norm.integrable_sq
      simpa only [hUI] using hh
    have hdom := signed_moment_of_domination μ μ₀ Cμ hCμ.le hμ _ hI (fun z=>sq_nonneg _)
    have hrow' := (hrow hχ hζ hf hφ hε hd hd₁ hq ha (hwindow hu) (hwindow hv') hv.1 huv x hx)
    refine hinc.trans ((mul_le_mul_of_nonneg_left (hdom.trans (mul_le_mul_of_nonneg_left hrow' hCμ.le))
      (Nat.cast_nonneg N)).trans_eq ?_)
    dsimp [V]
    ring
  obtain ⟨G,hGi,hG,hmean⟩ := arr_weighted_continuous ν F k hce hV
    (by positivity : 0 ≤ 2 * (N:ℝ) * M) hFm
    (fun u hu v hv => (hFinc u hu v hv).1) hFintegral
  refine ⟨G,hGi,?_,hmean⟩
  intro Z t ht
  have hF₀ : F c Z = 0 := by simp [F, arr_weighted_Z]
  have hFt : F t Z = arr_weighted_Z μ J g c t Z := by
    unfold F arr_weighted_Z
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le ht.1] at hu
    simp_rw [heq u ⟨hu.1, hu.2.trans ht.2⟩]
  simpa only [hF₀,hFt,sub_zero] using hG Z t ht

end ChaosF.Proofs
