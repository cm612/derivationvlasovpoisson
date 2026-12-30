module

public import RieszChaos.Setting.Linearised

/-! # Transport of a linearised propagator by a conjugation (prefix `sdva_`, item (2), abstract part)

If `U'` is a linearised propagator for the generators `T'` on `[0,t₀]` (on `L²(μ')`), and `J : L²(μ') → L²(μ)`,
`I : L²(μ) → L²(μ')` are mutually inverse bounded operators with `J T'_q I = -T_{t₀-q}`, then
`V t s = J U'(t₀-t, t₀-s) I` is a linearised propagator for `T` on `[0,t₀]`. -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

open RieszChaos

lemma sdva_transport {μ μ' : Measure Phase} {t₀ : ℝ} {K K' : ℝ → Phase → Phase → ℝ}
    {T : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)} {T' : ℝ → (Lp ℝ 2 μ' →L[ℝ] Lp ℝ 2 μ')}
    {U' : ℝ → ℝ → (Lp ℝ 2 μ' →L[ℝ] Lp ℝ 2 μ')}
    (hU' : IsLinearisedPropagator (Set.Icc 0 t₀) K' T' U')
    (hUc : ContinuousOn (fun p : ℝ × ℝ => U' p.1 p.2) (Set.Icc 0 t₀ ×ˢ Set.Icc 0 t₀))
    (hT : ContinuousOn T (Set.Icc 0 t₀))
    (hrep : ∀ t ∈ Set.Icc 0 t₀, RepresentsIntegralOperator (K t) (T t))
    (JC : Lp ℝ 2 μ' →L[ℝ] Lp ℝ 2 μ) (JI : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ')
    (hJI_JC : ∀ F : Lp ℝ 2 μ', JI (JC F) = F)
    (hJC_JI : ∀ G : Lp ℝ 2 μ, JC (JI G) = G)
    (hgen : ∀ q ∈ Set.Icc 0 t₀, JC ∘L T' q ∘L JI = -T (t₀ - q)) :
    IsLinearisedPropagator (Set.Icc 0 t₀) K T
      (fun t s => JC ∘L U' (t₀ - t) (t₀ - s) ∘L JI) := by
  have hmem : ∀ x ∈ Set.Icc (0 : ℝ) t₀, t₀ - x ∈ Set.Icc (0 : ℝ) t₀ := fun x hx =>
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  refine ⟨?_, ?_, ?_, ?_, hrep⟩
  · -- identity
    intro s hs
    show JC ∘L U' (t₀ - s) (t₀ - s) ∘L JI = 1
    rw [hU'.identity (t₀ - s) (hmem s hs)]
    refine ContinuousLinearMap.ext fun F => ?_
    simp [hJC_JI]
  · -- composition
    intro t ht s hs r hr
    show (JC ∘L U' (t₀ - t) (t₀ - s) ∘L JI) ∘L (JC ∘L U' (t₀ - s) (t₀ - r) ∘L JI)
      = JC ∘L U' (t₀ - t) (t₀ - r) ∘L JI
    have hc := hU'.composition (t₀ - t) (hmem t ht) (t₀ - s) (hmem s hs) (t₀ - r) (hmem r hr)
    refine ContinuousLinearMap.ext fun F => ?_
    have h2 : U' (t₀ - t) (t₀ - s) (U' (t₀ - s) (t₀ - r) (JI F))
        = U' (t₀ - t) (t₀ - r) (JI F) :=
      congrArg (fun L : Lp ℝ 2 μ' →L[ℝ] Lp ℝ 2 μ' => L (JI F)) hc
    simp only [ContinuousLinearMap.comp_apply, hJI_JC, h2]
  · -- integral equation
    intro s hs t ht F
    show JC (U' (t₀ - t) (t₀ - s) (JI F))
      = F - ∫ r in s..t, T r (JC (U' (t₀ - r) (t₀ - s) (JI F)))
    set G := JI F with hG
    set Ψ : ℝ → Lp ℝ 2 μ := fun r => T r (JC (U' (t₀ - r) (t₀ - s) G)) with hΨ
    have hab : Set.uIcc (t₀ - s) (t₀ - t) ⊆ Set.Icc 0 t₀ :=
      Set.uIcc_subset_Icc (hmem s hs) (hmem t ht)
    have h1 := hU'.integral_eq (t₀ - s) (hmem s hs) (t₀ - t) (hmem t ht) G
    have hint := hU'.integrable (t₀ - s) (hmem s hs) (t₀ - t) (hmem t ht) G
    have h2 : JC (U' (t₀ - t) (t₀ - s) G)
        = F - ∫ q in (t₀ - s)..(t₀ - t), -(Ψ (t₀ - q)) := by
      rw [h1, map_sub, hJC_JI]
      congr 1
      rw [← ContinuousLinearMap.intervalIntegral_comp_comm JC hint]
      refine intervalIntegral.integral_congr fun q hq => ?_
      have hq' : q ∈ Set.Icc (0 : ℝ) t₀ := hab hq
      show JC (T' q (U' q (t₀ - s) G)) = -(Ψ (t₀ - q))
      have key : JC (T' q (U' q (t₀ - s) G)) = (JC ∘L T' q ∘L JI) (JC (U' q (t₀ - s) G)) := by
        simp [hJI_JC]
      rw [key, hgen q hq']
      simp only [hΨ, sub_sub_cancel]
      rfl
    have hc : ∫ q in (t₀ - s)..(t₀ - t), Ψ (t₀ - q) = ∫ r in t..s, Ψ r := by
      have := intervalIntegral.integral_comp_sub_left Ψ t₀ (a := t₀ - s) (b := t₀ - t)
      rw [this]
      simp only [sub_sub_cancel]
    rw [h2]
    simp only [intervalIntegral.integral_neg]
    rw [hc, intervalIntegral.integral_symm]
    abel
  · -- integrability
    intro s hs t ht F
    have hcontU : ContinuousOn (fun r : ℝ => U' (t₀ - r) (t₀ - s)) (Set.Icc 0 t₀) := by
      have hc1 : ContinuousOn (fun r : ℝ => (t₀ - r, t₀ - s)) (Set.Icc 0 t₀) :=
        ((continuous_const.sub continuous_id).continuousOn).prodMk continuousOn_const
      have hmaps : Set.MapsTo (fun r : ℝ => (t₀ - r, t₀ - s)) (Set.Icc 0 t₀)
          (Set.Icc 0 t₀ ×ˢ Set.Icc 0 t₀) := fun r hr => ⟨hmem r hr, hmem s hs⟩
      exact hUc.comp hc1 hmaps
    have hcontV : ContinuousOn (fun r : ℝ => JC (U' (t₀ - r) (t₀ - s) (JI F))) (Set.Icc 0 t₀) :=
      JC.continuous.comp_continuousOn (hcontU.clm_apply continuousOn_const)
    have hcontW : ContinuousOn (fun r : ℝ => T r (JC (U' (t₀ - r) (t₀ - s) (JI F))))
        (Set.Icc 0 t₀) := hT.clm_apply hcontV
    show IntervalIntegrable (fun r : ℝ => T r (JC (U' (t₀ - r) (t₀ - s) (JI F)))) volume s t
    exact (hcontW.mono (Set.uIcc_subset_Icc hs ht)).intervalIntegrable

end RieszChaos.ProofsB
