module
public import RieszChaos.ProofsB.Cut.MixShiftSplit
public import RieszChaos.ProofsB.Cut.MixJetZChord

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Set Filter Finset MeasureTheory
open scoped ENNReal

/-- A single row in the expansion of the shifted density, in the
actual mixture law. The reference field here is that law's own field.
The difference from the field generating the flow is estimated separately. -/
def cut_mix_shift_part (D : CutTrial) (K : Set ℝ) (sc : ℝ → MidScales) (m : Fin 11) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ z ∈ K, ∀ s ∈ Icc 0 D.T,
    let V := midPhysicalE2Part (N:=N) D.α D.T (D.F N) D.flow.Φ D.χ (sc z) s m
    Measurable V ∧ (∫⁻ X, ENNReal.ofReal |V X| ∂productLaw (D.F N) s N) ≤
      ENNReal.ofReal (C*(N:ℝ)^η*|midRawResidualScale (sc z) N|)

theorem cut_mix_shift_eq (D : CutTrial) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    {N : ℕ} (hn : 1 ≤ N) {a : MidScales} (ha : MidPhysicalScales a N)
    {s : ℝ} (hs : s ∈ Icc 0 D.T) (X : Config N) :
    midPhysicalE2Density D.α D.T (D.F N) D.flow.Φ D.χ a s X =
      ∑ m : Fin 11, midPhysicalE2Part D.α D.T (D.F N) D.flow.Φ D.χ a s m X := by
  obtain ⟨_,_,_,hc,hcB,hν,hL,hL1⟩ := ha
  have he := cut_mix_A_eq D hm hn hc hcB hν hL.le hL1 hs
  unfold midPhysicalE2Density midPhysicalE2Part
  rw [he]
  exact cut_shifted_sum_parts (f:=D.F N) D.frame hc hcB (profileTimeInterval_subset hs) _ _ _ _ X

theorem cut_mix_shift_sum (D : CutTrial) {K : Set ℝ} {sc : ℝ → MidScales}
    (hsc : ShellMidScaleData K sc) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (H : ∀ m, cut_mix_shift_part D K sc m) :
    ∀ η : ℝ, 0 < η → ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ z ∈ K, ∀ s ∈ Icc 0 D.T,
      let V := midPhysicalE2Density (N:=N) D.α D.T (D.F N) D.flow.Φ D.χ (sc z) s
      Measurable V ∧ (∫⁻ X, ENNReal.ofReal |V X| ∂productLaw (D.F N) s N) ≤
        ENNReal.ofReal (C*(N:ℝ)^η*|midRawResidualScale (sc z) N|) := by
  intro η hη
  choose C hC HC using fun m => H m η hη
  refine ⟨∑ m, C m,sum_nonneg fun m _ => hC m,?_⟩
  filter_upwards [Filter.eventually_all.mpr HC,mid_physical_scales_eventually hsc,
    eventually_ge_atTop (1:ℕ)] with N hh ha hn z hz s hs V
  let W (m : Fin 11) := midPhysicalE2Part (N:=N) D.α D.T (D.F N) D.flow.Φ D.χ (sc z) s m
  let B (m : Fin 11) := ENNReal.ofReal (C m*(N:ℝ)^η*|midRawResidualScale (sc z) N|)
  have he : ∀ X, V X = ∑ m, W m X := cut_mix_shift_eq D hm hn (ha z hz) hs
  have hW : ∀ m, Measurable (W m) := fun m => (hh m z hz s hs).1
  constructor
  · rw [funext he]
    exact Finset.measurable_sum _ fun m _ => hW m
  · have ht := mid_lintegral_finite_parts (μ:=productLaw (D.F N) s N) V W hW he B
      (fun m => (hh m z hz s hs).2)
    refine ht.trans_eq ?_
    unfold B
    rw [← ENNReal.ofReal_sum_of_nonneg (fun m _ => by positivity [hC m]),sum_mul,sum_mul]

end RieszChaos.ProofsB
