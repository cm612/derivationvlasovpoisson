module

public import VPFPChaos.Tracking.H4.Close.BTilt
public import VPFPChaos.Tracking.H4.Close.BAppend

/-!
# Domination of the tilted, cut-off marginal by the level `k+j` density

With `wt_k ≤ e^{jL} wt_{k+j}` (iterated one-label tilt) and the density identity
`∫ wt_l G(Z_{1..l}) dP = ∫ G hdens_l dz` (from `hk_l ≤ D · vol`), the lintegral of
`wt_k · 1_A(Z_{1..k}) F(Z_{1..k}, Z_{k+1..k+j})` is bounded by `e^{jL}` times an integral of
`F` against the density of the level-`(k+j)` marginal over `A × (Fin j → Phase)`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open CoulombCutoff MeasureTheory Set
open VPFPChaos.Tracking.Interface
open scoped NNReal ENNReal

/-- A finite measure dominated by `D · vol` is the density measure of its Radon-Nikodym derivative. -/
theorem trkH4b_rep {l : ℕ} (μ : Measure (Fin l → Phase)) [IsFiniteMeasure μ] {D : ℝ≥0∞}
    (hle : μ ≤ D • (volume : Measure (Fin l → Phase))) :
    μ = (volume : Measure (Fin l → Phase)).withDensity
      (fun z => ENNReal.ofReal (μ.rnDeriv volume z).toReal) := by
  have : SigmaFinite (volume : Measure Phase) := inferInstance
  have : SigmaFinite (volume : Measure (Fin l → Phase)) := by
    rw [volume_pi]; infer_instance
  have hac : μ ≪ volume := Measure.absolutelyContinuous_of_le_smul hle
  have hrepr : volume.withDensity (μ.rnDeriv volume) = μ :=
    Measure.withDensity_rnDeriv_eq μ volume hac
  have hfin : μ univ < ⊤ := measure_lt_top μ univ
  have hrn_ne : ∫⁻ z, μ.rnDeriv volume z ∂volume ≠ ⊤ :=
    ne_top_of_le_ne_top (ne_of_lt hfin) Measure.lintegral_rnDeriv_le
  have hae_lt : ∀ᵐ z ∂(volume : Measure (Fin l → Phase)), μ.rnDeriv volume z < ⊤ :=
    ae_lt_top (Measure.measurable_rnDeriv μ volume) hrn_ne
  have hae_eq : (fun z => ENNReal.ofReal (μ.rnDeriv volume z).toReal)
      =ᵐ[volume] μ.rnDeriv volume := by
    filter_upwards [hae_lt] with z hz
    exact ENNReal.ofReal_toReal hz.ne
  exact ((withDensity_congr_ae hae_eq).trans hrepr).symm

/-- The weight is invariant under an index identity `k1 = k2`. -/
theorem trkH4b_weight_idx (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ) (E : ℝ → Pos → Pos)
    {n : ℕ} (α : ℝ) (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    {Z : Config n × Noise n → ℝ → Config n} {t s : ℝ} (ω : Config n × Noise n)
    {k1 k2 : ℕ} (h : k1 = k2) (hk1 : k1 ≤ n) (hk2 : k2 ≤ n) :
    trkH4_weight φ m N b M0 T E k1 hk1 α u Gfun mfun Z t s ω
      = trkH4_weight φ m N b M0 T E k2 hk2 α u Gfun mfun Z t s ω := by
  subst h
  rfl

/-- Iterated one-label tilt: `wt_k ≤ e^{iL} wt_{k+i}`. -/
theorem trkH4b_weight_le_iter (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ) (E : ℝ → Pos → Pos)
    {n : ℕ} (α : ℝ) (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    {Z : Config n × Noise n → ℝ → Config n} {t s : ℝ} {L : ℝ}
    (hL : ∀ z : Phase, |α * (u s z - mfun t)| ≤ L) (ω : Config n × Noise n) :
    ∀ (i k : ℕ) (hk : k ≤ n) (hki : k + i ≤ n),
      trkH4_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω
        ≤ Real.exp ((i : ℝ) * L) * trkH4_weight φ m N b M0 T E (k + i) hki α u Gfun mfun Z t s ω := by
  intro i
  induction i with
  | zero =>
    intro k hk hki
    rw [trkH4b_weight_idx φ m N b M0 T E α u Gfun mfun ω (Nat.add_zero k) hk hki]
    simp
  | succ i ih =>
    intro k hk hki
    have hk1 : k < n := by omega
    have hstep := trkH4b_weight_le_succ (φ := φ) (m := m) (N := N) (b := b) (M0 := M0)
      (T := T) (E := E) (Gfun := Gfun) (Z := Z) (mfun := mfun) (u := u) (α := α) (t := t)
      (s := s) hk1 hL ω
    have hih := ih (k + 1) (by omega) (by omega)
    have hidx : trkH4_weight φ m N b M0 T E (k + 1 + i) (by omega) α u Gfun mfun Z t s ω
        = trkH4_weight φ m N b M0 T E (k + (i + 1)) hki α u Gfun mfun Z t s ω :=
      trkH4b_weight_idx φ m N b M0 T E α u Gfun mfun ω (by omega) (by omega) hki
    have he : Real.exp (((i + 1 : ℕ) : ℝ) * L) = Real.exp L * Real.exp ((i : ℝ) * L) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    calc trkH4_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω
        ≤ Real.exp L * trkH4_weight φ m N b M0 T E (k + 1) (by omega) α u Gfun mfun Z t s ω :=
          hstep
      _ ≤ Real.exp L * (Real.exp ((i : ℝ) * L)
            * trkH4_weight φ m N b M0 T E (k + 1 + i) (by omega) α u Gfun mfun Z t s ω) :=
          mul_le_mul_of_nonneg_left hih (Real.exp_pos _).le
      _ = Real.exp (((i + 1 : ℕ) : ℝ) * L)
            * trkH4_weight φ m N b M0 T E (k + (i + 1)) hki α u Gfun mfun Z t s ω := by
          rw [he, ← hidx, mul_assoc]

end VPFPChaos.Tracking.H4.Close
