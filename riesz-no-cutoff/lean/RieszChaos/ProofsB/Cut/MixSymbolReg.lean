module

public import RieszChaos.ProofsB.Cut.MixSymbolKernel
public import RieszChaos.ProofsB.Cut.MixJetShellField
public import RieszChaos.ProofsB.M3.KernelJets

/-! # Continuity of the shell kernel for a bounded continuous symbol -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Filter
open scoped InnerProductSpace

/-- The field term is continuous. -/
theorem cut_mix_G_continuous (D : CutTrial) {N : ℕ} (hN : 1 ≤ N)
    {t : ℝ} (ht : t ∈ profileTimeInterval D.T) {r : ℝ} (hr : 0 < r)
    (ha : Continuous (D.a N t)) {S : ℝ} (hS : ∀ z, ‖D.a N t z‖ ≤ S) :
    Continuous (cut_mix_G D r N t) := by
  let _ : IsProbabilityMeasure (vlasovMeasure (D.F N) t) := D.prob N hN t ht
  let K := shellRieszKernel D.α D.χ r
  obtain ⟨C, hC, HK⟩ := mthree_kernel_jet_bounds (α := D.α) D.hχ 0
  have hKm : Continuous K := (mthree_kernel_smooth D.hχ hr).continuous
  have hKb (x : Pos) : ‖K x‖ ≤ C * r ^ (-D.α) := by
    have h := HK r hr 0 le_rfl x
    rw [norm_iteratedFDeriv_zero, Nat.cast_zero, sub_zero] at h
    by_cases hx : ‖x‖ ≤ 2 * r
    · simpa [K, hx] using h
    · exact (by simpa [K, hx] using h : ‖K x‖ ≤ 0).trans (by positivity)
  have hbound (x : Pos) (w : Phase) :
      ‖⟪D.a N t w, K (position w - x)⟫_ℝ‖ ≤ S * (C * r ^ (-D.α)) :=
    (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
      (mul_le_mul (hS w) (hKb _) (norm_nonneg _) ((norm_nonneg _).trans (hS w)))
  have hmeas (x : Pos) : Continuous fun w : Phase => ⟪D.a N t w, K (position w - x)⟫_ℝ :=
    ha.inner (hKm.comp ((continuous_fst).sub continuous_const))
  have hcont (w : Phase) : Continuous fun x : Pos => ⟪D.a N t w, K (position w - x)⟫_ℝ :=
    continuous_const.inner (hKm.comp (continuous_const.sub continuous_id))
  unfold cut_mix_G
  exact continuous_of_dominated (fun x => (hmeas x).aestronglyMeasurable)
    (fun x => ae_of_all _ fun w => hbound x w)
    (integrable_const _) (ae_of_all _ fun w => hcont w)

/-- The shell kernel is jointly continuous at each time. -/
theorem cut_mix_q_continuous (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {N : ℕ} (hN : 1 ≤ N)
    {t : ℝ} (ht : t ∈ profileTimeInterval D.T) {r : ℝ} (hr : 0 < r)
    (ha : Continuous (D.a N t)) {S : ℝ} (hS : ∀ z, ‖D.a N t z‖ ≤ S) :
    Continuous (Function.uncurry (cut_mix_q D r N t)) := by
  obtain ⟨F, hF, HE⟩ := cut_mix_shell_field_jets D hm
  let K := shellRieszKernel D.α D.χ r
  let E := shellRieszField D.α D.χ r (D.F N) t
  have hKm : Continuous K := (mthree_kernel_smooth D.hχ hr).continuous
  have hEm : Continuous E := (HE N hN r hr t ht).1.continuous
  have hG : Continuous (cut_mix_G D r N t) := cut_mix_G_continuous D hN ht hr ha hS
  have hlin (u v : Phase × Phase → Phase) (hu : Continuous u) (hv : Continuous v) :
      Continuous (fun p => cut_mix_lin D r N t (u p) (v p)) := by
    unfold cut_mix_lin
    exact (ha.comp hu).inner ((hKm.comp ((continuous_fst.comp hu).sub
      (continuous_fst.comp hv))).sub (hEm.comp (continuous_fst.comp hu)))
  have hGz : Continuous fun p : Phase × Phase => cut_mix_G D r N t (position p.1) :=
    hG.comp (continuous_fst.comp continuous_fst)
  have hGw : Continuous fun p : Phase × Phase => cut_mix_G D r N t (position p.2) :=
    hG.comp (continuous_fst.comp continuous_snd)
  have hzw := hlin (fun p => p.1) (fun p => p.2) continuous_fst continuous_snd
  have hwz := hlin (fun p => p.2) (fun p => p.1) continuous_snd continuous_fst
  have hc : Continuous fun _ : Phase × Phase => 2 * cut_mix_c D r N t :=
    continuous_const
  unfold cut_mix_q
  exact (((hzw.add hwz).sub (hGz.add hGw)).add hc)

end RieszChaos.ProofsB

