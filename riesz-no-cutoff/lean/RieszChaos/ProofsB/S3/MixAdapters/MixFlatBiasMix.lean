module

public import RieszChaos.ProofsB.S3.MixAdapters.MixFlatBias
public import RieszChaos.ProofsB.S3.MixAdapters.MixCentring
public import RieszChaos.ProofsB.S3.MixAdapters.MixLawProps

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace BigOperators ENNReal

namespace RieszChaos.ProofsB.MixAdapters

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

/-- Complete centring adapter for the mixture law: the conditional mean of
the integrated force under `vlasovMeasure (F N) s` differs from the field
integral of `g` by the flat-profile bias plus `2 η_N C_cap l^{-1+d}`. -/
lemma predictionForceBias_mixture_norm_le {α T : ℝ}
    {g : ℝ → Phase → ℝ} {flow : IndependentVlasovFlow α T g}
    {F : ℕ → ℝ → Phase → ℝ} {G : Phase → ℝ}
    (hα : IsRieszExponent α) (hflat : FlatProfile α T g)
    (hframe : IsVlasovFrame α T g flow.Φ)
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T g)) flow.Φ)
    (hGcont : Continuous G) (hGint : Integrable G)
    (hGpos : ∀ z : Phase, 0 ≤ G z)
    (hGmass : (∫ z : Phase, G z) = 1)
    (hnonneg : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, 0 ≤ g t z)
    (hF : ∀ (N : ℕ) (t : ℝ) (z : Phase), t ∈ profileTimeInterval T →
      F N t z = (1 - mixWeight N) * g t z + mixWeight N * mixComp G flow.Φ t z)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    {s u : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hu : u ∈ Set.Icc (0 : ℝ) (signH row N))
    {C_Q Cclose Ccap : ℝ} (hCQ : 0 ≤ C_Q) (hCclose : 0 ≤ Cclose) (hCcap : 0 ≤ Ccap)
    (hQb : ∀ Y W : Pos, ‖predictionQ α χ row N lval Y W‖ ≤ C_Q * lval ^ (-2 : ℝ))
    (hclose : ∀ t ∈ profileTimeInterval T, ∀ ξ : Phase,
      ∫ z : Phase, ‖predictionQ α χ row N lval (position (ξ - z)) (velocity (ξ - z)) -
          rieszKernel α (position (ξ - z))‖ ∂(vlasovMeasure g t) ≤
        Cclose * lval ^ (1 + (row.d : ℝ)))
    (hcap : ∀ z z' : Phase, ∫ r in (0 : ℝ)..(signH row N),
      ‖predictionQ α χ row N lval
        (position (independentRel flow.Φ s r z z'))
        (velocity (independentRel flow.Φ s r z z'))‖ ≤
      Ccap * lval ^ (-1 + (row.d : ℝ)))
    (i j k : Fin N) (z : Phase) :
    ‖((predictionOmitIndex (N := N) i j k).card : ℝ) •
        predictionForcePairMean α χ row N lval flow.Φ s u
          (vlasovMeasure (F N) s) z
      - predictionFieldIntegral α T g flow.Φ s u z‖ ≤
      Cclose * (signH row N * lval ^ (1 + (row.d : ℝ))) +
        3 * (Ccap * lval ^ (-1 + (row.d : ℝ))) / (N : ℝ) +
        2 * mixWeight N * (Ccap * lval ^ (-1 + (row.d : ℝ))) := by
  let c : ℝ := ((predictionOmitIndex (N := N) i j k).card : ℝ)
  let mF : Pos := predictionForcePairMean α χ row N lval flow.Φ s u
    (vlasovMeasure (F N) s) z
  let mg : Pos := predictionForcePairMean α χ row N lval flow.Φ s u
    (vlasovMeasure g s) z
  let field : Pos := predictionFieldIntegral α T g flow.Φ s u z
  let cap : ℝ := Ccap * lval ^ (-1 + (row.d : ℝ))
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have hcN : c ≤ (N : ℝ) := by
    have h := card_predictionOmitIndex_le_univ (N := N) i j k
    change ((predictionOmitIndex (N := N) i j k).card : ℝ) ≤ (N : ℝ)
    exact_mod_cast h
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hcap0 : 0 ≤ cap := mul_nonneg hCcap (Real.rpow_nonneg hl.le _)
  have hbias_g := flat_predictionForceBias_norm_le hα hflat flow hframe hflat.hT
    hχ row hrow hN hl hs hu hCQ hCclose hCcap hQb hclose hcap i j k z
  have hmean := predictionForcePairMean_mixture_sub_norm_le hα hflat hframe hclamped
    hGcont hGint hGpos hGmass hnonneg hF hχ row hrow N hN hs hu hcap z
  have halg : c • mF - field = (c • mg - field) + c • (mF - mg) := by
    dsimp [mF, mg]
    rw [smul_sub]
    abel
  have hstep1 : ‖c • mF - field‖ ≤
      (Cclose * (signH row N * lval ^ (1 + (row.d : ℝ))) +
        3 * cap / (N : ℝ)) + c * (2 * mixWeight N * ((1 / (N : ℝ)) * cap)) := by
    rw [halg]
    refine (norm_add_le _ _).trans (add_le_add hbias_g ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
    exact mul_le_mul_of_nonneg_left hmean hc0
  have hcNterm : c * (2 * mixWeight N * ((1 / (N : ℝ)) * cap)) ≤
      2 * mixWeight N * cap := by
    have hnonneg_term : 0 ≤ 2 * mixWeight N * ((1 / (N : ℝ)) * cap) := by
      have hη0 := mixWeight_nonneg N
      positivity
    calc c * (2 * mixWeight N * ((1 / (N : ℝ)) * cap))
        ≤ (N : ℝ) * (2 * mixWeight N * ((1 / (N : ℝ)) * cap)) :=
          mul_le_mul_of_nonneg_right hcN hnonneg_term
      _ = 2 * mixWeight N * cap := by
          field_simp [hNpos.ne']
  calc ‖((predictionOmitIndex (N := N) i j k).card : ℝ) •
        predictionForcePairMean α χ row N lval flow.Φ s u
          (vlasovMeasure (F N) s) z - field‖
      = ‖c • mF - field‖ := rfl
    _ ≤ (Cclose * (signH row N * lval ^ (1 + (row.d : ℝ))) +
        3 * cap / (N : ℝ)) + c * (2 * mixWeight N * ((1 / (N : ℝ)) * cap)) := hstep1
    _ ≤ (Cclose * (signH row N * lval ^ (1 + (row.d : ℝ))) +
        3 * cap / (N : ℝ)) + 2 * mixWeight N * cap :=
          add_le_add le_rfl hcNterm
    _ = Cclose * (signH row N * lval ^ (1 + (row.d : ℝ))) +
        3 * (Ccap * lval ^ (-1 + (row.d : ℝ))) / (N : ℝ) +
        2 * mixWeight N * (Ccap * lval ^ (-1 + (row.d : ℝ))) := by
          dsimp [cap]

end RieszChaos.ProofsB.MixAdapters
