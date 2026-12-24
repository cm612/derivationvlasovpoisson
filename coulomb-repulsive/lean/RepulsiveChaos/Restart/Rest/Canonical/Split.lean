module
public import RepulsiveChaos.Restart.Rest.Canonical.ShellB
public import RepulsiveChaos.Restart.Rest.Canonical.Partition
public import RepulsiveChaos.Restart.Shell.TinyBall

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

/-- Split a lag integral at the near radius. The shared boundary is null. -/
theorem lag_integral_split {δ : ℝ} {N : ℕ} (hδ : 0<δ) (hN : 1≤N)
    (g : ℝ → ℝ) (hg : IntegrableOn g (Icc 0 (avgTau δ N))) :
    (∫ u in Icc 0 (avgTau δ N),g u) =
      ∑ late : Bool, ∫ u in Icc (lagStart δ N late) (lagEnd δ N late),g u := by
  have hn : (1:ℝ)≤N := by exact_mod_cast hN
  have hR : 0≤radiusR δ N := by unfold radiusR;positivity
  have hRT : radiusR δ N≤avgTau δ N := by
    unfold radiusR avgTau
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  simpa [Fintype.sum_bool,lagStart,lagEnd,add_comm] using time_integral_partition (radiusR δ N) (avgTau δ N) hR hRT g hg

/-- Finite linearity of the primitive followed by the two-lag split.
The residual kernel is odd, as supplied by restart_shell_decompose. -/
theorem primitive_split (δ σ T pad Cdata cdata Csh : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) :
    ∃ N₀ : ℕ, ∀ (N : ℕ), N₀ ≤ N → 2 ≤ N →
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ t ∈ Icc 0 T, ∀ (K : Pos → Pos) (K₀ : Pos → Pos) (m : ℕ) (sh : Fin m → RestartShell),
      (∀ k, (sh k).Valid δ σ N Csh) → Continuous K₀ → (∀ x,K₀ (-x) = -K₀ x) →
      (∀ x, ‖K₀ x‖ ≤ Csh*(coreRadius δ N)^(-2:ℝ)) →
      (∀ x, K x = K₀ x+∑ k, (sh k).kernel x) → ∀ z z' : Phase,
      primitiveP f φ K N (avgTau δ N) t z z' =
        primitiveP f φ K₀ N (avgTau δ N) t z z' +
          ∑ k, ∑ late : Bool, shellPrimitive δ N late (sh k) f φ t z z' ∧
      primitiveB f φ K N (avgTau δ N) t z z' =
        primitiveB f φ K₀ N (avgTau δ N) t z z' +
          ∑ k, ∑ late : Bool, shellB δ N late (sh k) f φ t z z' := by
  by_cases hpad : 0<pad
  swap
  · exact ⟨0,fun N hN hN2 f hf => (hpad hf.pad_pos).elim⟩
  obtain ⟨N₀,hWin⟩ := avgTau_window δ T pad 1 hδ hδ' hpad one_pos
  refine ⟨N₀,?_⟩
  intro N hN hN2 f hf φ hφ t ht K K₀ m sh hsh hK₀ hodd₀ hb₀ hK z z'
  have hN1 : 1≤N := by omega
  have hw := (hWin N hN).2.2 t ht
  let τ := avgTau δ N
  have htw : t∈paddedWindow T pad := hw.2.1 ⟨le_rfl,by linarith [hw.2.2]⟩
  have hWeighted (w : ℝ → ℝ) (hc : Continuous w) :
      charge N * (∫ u in Icc 0 τ,w u*centredScore f K (t+u) (φ (t+u) t z) (φ (t+u) t z')) =
      charge N * (∫ u in Icc 0 τ,w u*centredScore f K₀ (t+u) (φ (t+u) t z) (φ (t+u) t z')) +
        ∑ k : Fin m, ∑ late : Bool, charge N * (∫ u in Icc (lagStart δ N late) (lagEnd δ N late),
          w u*centredScore f (sh k).kernel (t+u) (φ (t+u) t z) (φ (t+u) t z')) := by
    rw [weighted_kernel_partition hf hφ hw N K K₀ m (fun k => (sh k).kernel) hK₀ hodd₀
      ⟨_,hb₀⟩ (fun k => (hsh k).2.2.2.1) (fun k => (hsh k).2.2.2.2.1)
      (fun k => ⟨_,(hsh k).2.2.2.2.2.2.1⟩) hK w hc z z']
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    apply lag_integral_split hδ hN1
    have h := tp_G_continuousOn hf (hsh i).2.2.2.1 (hsh i).2.2.2.2.1
      ((hsh i).2.2.2.2.2.2.1) (le_trans (norm_nonneg _) ((hsh i).2.2.2.2.2.2.1 0)) hφ.1 htw z z'
    have hmap : MapsTo (fun u : ℝ => t+u) (Icc 0 τ) (paddedWindow T pad) :=
      fun u hu => hw.2.1 ⟨by linarith [hu.1],by linarith [hu.2]⟩
    exact (hc.continuousOn.mul (ContinuousOn.comp h (continuous_const.add continuous_id).continuousOn hmap)).integrableOn_Icc
  exact ⟨hWeighted (fun u=>1-u/τ) (by fun_prop),hWeighted (fun _=>τ⁻¹) continuous_const⟩

end RepulsiveChaos.RestartRest
