module

public import RieszChaos.ProofsB.SoftReverse.SdyDefs
public import RieszChaos.ProofsB.Lead.SplLead
public import RieszChaos.ProofsB.Lead.LimJ

/-! # S1: scale transfer, splitting and the `J`-bound at the scale `d_N` (prefix `sdf_`)

* `sdf_cutoff_cube`, `sdf_log_cube`: `d_{N^3}^{(σ/3)} = d_N^{(σ)}` and the same for `ℓ`.
* `sdf_split`: from an exact-Coulomb setup `D` at `σ/3` (hypothesis: the existence of such a setup is
  not in the library, see the report) the operator with kernel `sdyW χ (d N) f D.Φ t` splits as `P + R`.
* `sdf_J`: the `J`-bound `|⟨J0_t, J0_u⟩ - 4 ℓ_N β(t)| ≤ K t (1 + |log t|)` for `t ≤ u ≤ limT T0 B`,
  with `J0_t = ∫_0^t (W0_r + W0_r^T) dr`; the proof is that of `RieszChaos.LimJ.lim_J` with the frame `Φ0`
  an arbitrary Vlasov frame of `f` (`lim_J` needs an `ExactCoulombSetup` at `σ`, which needs `σ < 1/6`). -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.ProofsB

/-- The scale identity `d^{(σ/3)}_{N^3} = d^{(σ)}_N`. -/
lemma sdf_cutoff_cube (σ : ℝ) (N : ℕ) :
    softCutoffScale (σ / 3) (N ^ 3) = softCutoffScale σ N := by
  unfold softCutoffScale
  rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
  congr 1
  push_cast
  ring

/-- The scale identity `ℓ^{(σ/3)}_{N^3} = ℓ^{(σ)}_N`. -/
lemma sdf_log_cube (σ : ℝ) (N : ℕ) :
    softLogScale (σ / 3) (N ^ 3) = softLogScale σ N := by
  unfold softLogScale
  rw [sdf_cutoff_cube]

/-- **S1, splitting.** Given an exact-Coulomb setup `D` at the exponent `σ/3`, for `δ ∈ (0,1]` and every `N`
with `d_N ≤ δ`, the operator with kernel `sdyW χ (d_N) f D.Φ t` (`t ∈ [0,T0]`) is represented by an operator
`T0op` which splits as `P + R`, `‖P‖_HS ≤ K` and `‖R‖_{S4} ≤ C δ^{1/4}` with `C, K` independent of `N, t`. -/
theorem sdf_split {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup (σ / 3) T0 χ f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 1 ≤ N → softCutoffScale σ N ≤ δ →
        ∀ t ∈ softTimeInterval T0, ∃ T0op : ExactCoulombSpace f →L[ℝ] ExactCoulombSpace f,
          RepresentsIntegralOperator (sdyW χ (softCutoffScale σ N) f D.Φ t) T0op ∧
          ∃ P R : ExactCoulombSpace f →L[ℝ] ExactCoulombSpace f, T0op = P + R ∧
            (∃ h : IsHilbertSchmidt P, hsNorm P h ≤ K) ∧
            (∃ h : IsSchatten4 R, schatten4Norm R h ≤ C * δ ^ ((1 : ℝ) / 4)) := by
  obtain ⟨C, hC0, hsp⟩ := spl_split_quarter D
  refine ⟨C, hC0, fun δ hδ hδ1 => ?_⟩
  obtain ⟨K, hK0, hK⟩ := hsp δ hδ hδ1
  refine ⟨K, hK0, fun N hN hdN t ht => ?_⟩
  have hN3 : 1 ≤ N ^ 3 := Nat.one_le_pow _ _ hN
  have hdN' : softCutoffScale (σ / 3) (N ^ 3) ≤ δ := by
    rw [sdf_cutoff_cube]
    exact hdN
  obtain ⟨P, R, hPR, hP, hR⟩ := hK (N ^ 3) hN3 hdN' t ht
  refine ⟨D.ops.Td (N ^ 3) t, ?_, P, R, hPR, hP, hR⟩
  have hrep := D.ops.Td_rep (N ^ 3) t ht
  rw [sdf_cutoff_cube] at hrep
  exact hrep

/-- **S1, the `J`-bound.** For `N ≥ 2`, `0 < t ≤ u ≤ limT T0 B`, with `J0_t = ∫_0^t (W0_r + W0_r^T) dr`
and `W0 = sdyW χ (d_N) f Φ0` (`Φ0` any Vlasov frame of `f`):
`|⟨J0_t, J0_u⟩_{L²(μ⊗μ)} - 4 ℓ_N β(t)| ≤ K t (1 + |log t|)`, `μ = vlasovMeasure f 0`. -/
theorem sdf_J {σ T0 : ℝ} {χ : ℝ → ℝ} {B : RieszChaos.SoftBounds} {f : ℝ → Phase → ℝ}
    {fd : ℕ → ℝ → Phase → ℝ} (h : SoftSetup σ T0 χ B f fd) {Φ0 : ℝ → ℝ → Phase → Phase}
    (hΦ0 : IsSoftVlasovFrameOn T0 f Φ0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 2 ≤ N → ∀ t u : ℝ, 0 < t → t ≤ u → u ≤ RieszChaos.LimJ.limT T0 B →
      |∫ p : Phase × Phase,
          (∫ r in (0:ℝ)..t, (sdyW χ (softCutoffScale σ N) f Φ0 r p.1 p.2
              + sdyW χ (softCutoffScale σ N) f Φ0 r p.2 p.1)) *
          (∫ r in (0:ℝ)..u, (sdyW χ (softCutoffScale σ N) f Φ0 r p.1 p.2
              + sdyW χ (softCutoffScale σ N) f Φ0 r p.2 p.1))
          ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))
        - 4 * softLogScale σ N * softBeta f t|
        ≤ K * t * (1 + |Real.log t|) := by
  have hΦ : SoftVlasovFrameFields T0 f Φ0 := softVlasovFrameFields_of_isSoftVlasovFrameOn hΦ0
  have hb : SoftProfileCoulomb T0 f := h.limiting.toSoftProfileCoulomb
  have hTT0 := RieszChaos.LimJ.limT_le_T0 T0 B
  have hTpos := RieszChaos.LimJ.limT_pos B h.hT0
  obtain ⟨C, hC0, hcr⟩ := crs_final hb h.hT0 hΦ h.cutoff (le_max_right B.field_lipschitz 0)
    (RieszChaos.LimJ.lim_lip h.limiting)
  have hcross : ∃ C : ℝ, 0 ≤ C ∧ ∀ d r h' : ℝ, 0 < d → d < 1 → 0 < h' → 0 ≤ r →
      r + h' ≤ RieszChaos.LimJ.limT T0 B →
      |h' * (∫ p : Phase × Phase, SoftGrad.bSourceKernel χ d f Φ0 r p.1 p.2 *
          SoftGrad.bSourceKernel χ d f Φ0 (r + h') p.1 p.2
          ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))) - 2 * Real.pi * landauCoefficient f r|
        ≤ C * (h' ^ (1 / 12 : ℝ) + d / h') ∧
      |∫ p : Phase × Phase, SoftGrad.bSourceKernel χ d f Φ0 r p.1 p.2 *
          SoftGrad.bSourceKernel χ d f Φ0 (r + h') p.1 p.2
          ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))| ≤ C / h' ∧
      ∫ p : Phase × Phase, (SoftGrad.bSourceKernel χ d f Φ0 r p.1 p.2) ^ 2
          ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) ≤ C / d := by
    refine ⟨C, hC0, fun d r h' hd hd1 hh hr hrh => ?_⟩
    have hT := RieszChaos.LimJ.limT_le_inv T0 B hrh
    have hh1 : h' ≤ 1 / (max B.field_lipschitz 0 + 1) := by
      have : h' ≤ r + h' := by linarith
      linarith
    have hrS : r ∈ softTimeInterval T0 := ⟨hr, by linarith [RieszChaos.LimJ.limT_le_T0 T0 B]⟩
    have hrhS : r + h' ∈ softTimeInterval T0 :=
      ⟨by linarith, by linarith [RieszChaos.LimJ.limT_le_T0 T0 B]⟩
    exact hcr d r h' hd hd1 hh hh1 hrS hrhS
  obtain ⟨K, hK0, hKb⟩ := HsjB.soft_HS_J hb h.hT0 hΦ h.cutoff hTpos hTT0 hcross
  refine ⟨K, hK0, fun N hN t u ht htu hu => ?_⟩
  have hNpos : (0 : ℝ) < N := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hd0 : 0 < softCutoffScale σ N := softCutoffScale_pos (by omega)
  have hd1 : softCutoffScale σ N < 1 := by
    unfold softCutoffScale
    apply Real.rpow_lt_one_of_one_lt_of_neg
    · exact_mod_cast (show 1 < N by omega)
    · linarith [h.hσ0]
  have key := hKb (softCutoffScale σ N) hd0 hd1 t u ht htu hu
  unfold softLogScale
  exact key

end RieszChaos.ProofsB
