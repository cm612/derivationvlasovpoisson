module
public import RieszChaos.ProofsB.Cut.TriBallistic
public import RieszChaos.ProofsB.Cut.PathBallistic

public import RieszChaos.ProofsB.Cut.TriGeometry
public import RieszChaos.ProofsB.S5.Sharp.SharpFreeReference
public import RieszChaos.ProofsB.S3.GoodRowDefs

@[expose] public section

namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Function
open scoped Topology ENNReal

theorem cut_path_tri_predicted_ballistic_conditional {α T : ℝ} {g : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T g) (hg : SgcPath α T g)
    (hΦ : IsVlasovCharacteristicFamily α T g flow.Φ) (hT : 0 ≤ T)
    {χ : ℝ → ℝ} {row : ScalesRow} (hrow : IsSignScaleRow row) (n : ℕ) {D : ℝ}
    (hD : 0 ≤ D) :
    let X := fun (N : ℕ) s u (i j : Fin N) (Z : Config N) =>
      position (independentPath flow.Φ s u (Z i)) -
        position (independentPath flow.Φ s u (Z j))
    let Xpred := fun (N : ℕ) s u (i j : Fin N) (Z : Config N) =>
      position (predictedPath α χ row flow.Φ n s N i j i u Z) -
        position (predictedPath α χ row flow.Φ n s N i j j u Z)
    (∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 T, ∀ u ∈ Icc 0 (signH row N),
      ∀ (i j : Fin N) (Z : Config N), i ≠ j →
        PredictionGoodRow 1 α T g χ row flow s N Z →
        ‖X N s u i j Z - Xpred N s u i j Z‖ ≤ D * signRstar row N) →
    ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 T, ∀ u ∈ Icc 0 (signH row N),
      ∀ (i j : Fin N) (Z : Config N), i ≠ j →
        PredictionGoodRow 1 α T g χ row flow s N Z →
        ‖Xpred N s u i j Z‖ ≤ 2 * signRstar row N →
        ∀ V : ℝ, ‖velocity (Z i) - velocity (Z j)‖ ≤ V →
          ‖position (Z i) - position (Z j) + u • (velocity (Z i) - velocity (Z j))‖ ≤
            C * (1 + V) * (signRstar row N + u * signH row N ^ 2) := by
  intro X Xpred hpert
  obtain ⟨K, hK, hrem⟩ := cut_path_independent_remainder hg hΦ hT
  have hrowh : 0 < (row.h : ℝ) := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hlim : Tendsto (fun N : ℕ => signH row N) atTop (𝓝 0) := by
    simpa [signH, lengthScale, Function.comp_def] using
      (tendsto_rpow_neg_atTop hrowh).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlim' : Tendsto (fun N : ℕ => K * signH row N ^ 2) atTop (𝓝 0) := by
    simpa using (hlim.pow 2).const_mul K
  have hsmall := hlim'.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  refine ⟨2 * (D + 2) + 4 * K, by positivity, ?_⟩
  filter_upwards [hpert, hsmall, eventually_ge_atTop (1 : ℕ)] with N hpert hsmall hN
  intro s hs u hu i j Z hij hgood henc V hV
  have hv0 : 0 ≤ V := (norm_nonneg _).trans hV
  have hu0 : 0 ≤ u := hu.1
  have hR := (signRstar_pos row hN).le
  have hu1 : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans (signH_le_one hrow hN)⟩
  have hr := hrem s hs u hu1 (Z i) (Z j)
  have hab := cut_tri_absorb_ballistic hK hu hsmall hV hr
    (hpert s hs u hu i j Z hij hgood) henc
  refine hab.trans ?_
  have hA : 2 * (D + 2) ≤ (2 * (D + 2) + 4 * K) * (1 + V) := by
    nlinarith only [hK, mul_nonneg (show 0 ≤ 2 * (D + 2) + 4 * K by positivity) hv0]
  have hB : 4 * K * V ≤ (2 * (D + 2) + 4 * K) * (1 + V) := by
    nlinarith only [hD, hK, mul_nonneg (show 0 ≤ 2 * (D + 2) by positivity) hv0]
  let M := (2 * (D + 2) + 4 * K) * (1 + V)
  calc
    _ ≤ M * signRstar row N + M * (u * signH row N ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_right hA hR)
        (mul_le_mul_of_nonneg_right hB (by positivity))
    _ = _ := by dsimp [M]; ring

end RieszChaos.ProofsB
