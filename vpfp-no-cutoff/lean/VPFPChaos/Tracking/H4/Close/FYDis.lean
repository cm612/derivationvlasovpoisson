module

public import VPFPChaos.Tracking.H4.Close.YMeas
public import VPFPChaos.Tracking.H4.Close.FCompInt

/-!
# Discharge of `hYm`, `hYb` for the source integrability (coordinator item)

`trkH4y_Y_meas_bdd` gives, for `l ≤ n`, measurability and boundedness of `s ↦ Y_l(s)` on `[0,t]`;
for `l > n` the convention `Y_l = 0` gives both trivially. Hence `trkH4f_compInt` applies with
`hYm`, `hYb` for all `k'' ≤ n + 2`. The `trkH4` hypotheses are converted to the `trkH2` ones of
`trkH4y_Y_meas_bdd` by the bridges of `YBridge.lean`.
Main declaration: `trkH4f_compInt_discharged`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open CoulombCutoff MeasureTheory Set Filter
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface

/-- `hYm` and `hYb` for `Y_k`, all `k ≤ n + 2`. -/
theorem trkH4f_Yc_discharge {T C0 m κ : ℝ} (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    {φ : Pos → ℝ} (hφ : trkH4_Mollifier φ) {b M0 L0 : ℝ} (hb : 0 < b) (hM0 : 0 < M0)
    (hL0 : 2 * b + 1 < L0) {N : ℕ} {ν : ℝ} (hN : 2 ≤ N) (hrange : InRange L0 ν N)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase} {C₀' : ℝ} (hC₀ : 0 < C₀')
    (hRef : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ)
    {n : ℕ} (hn1 : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ)) (hn2 : (n : ℝ) ≤ (N : ℝ))
    {Z : Config n × Noise n → ℝ → Config n}
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkH4_IsSolN N ν T ω.1 ω.2 (Z ω))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ}
    (hB : trkH4_Backward ν t E u Gfun)
    {α : ℝ} (hα : α = 0 ∨ α = (trkH4_a N) ^ 2 ∨ α = -((trkH4_a N) ^ 2))
    {lam : ℝ → ℝ} (hlam : trkH4_lamODE lam T) {q : ℕ} (hq : 1 ≤ q) :
    (∀ k'' ≤ n + 2, AEStronglyMeasurable
      (fun r => trkH4_Yc φ m N b M0 T E k'' q α u Gfun mfun fIn W Z lam t r)
      (volume.restrict (Icc 0 t))) ∧
    (∃ K : ℝ, ∀ k'' ≤ n + 2, ∀ r ∈ Icc (0 : ℝ) t,
      |trkH4_Yc φ m N b M0 T E k'' q α u Gfun mfun fIn W Z lam t r| ≤ K) := by
  classical
  have hmain : ∀ l : ℕ, ∃ C : ℝ, l ≤ n →
      AEStronglyMeasurable (fun s => trkH4_Yc φ m N b M0 T E l q α u Gfun mfun fIn W Z lam t s)
        (volume.restrict (Icc 0 t)) ∧ ∀ s ∈ Icc (0 : ℝ) t,
        |trkH4_Yc φ m N b M0 T E l q α u Gfun mfun fIn W Z lam t s| ≤ C := by
    intro l
    by_cases hl : l ≤ n
    · obtain ⟨hm1, C, hC⟩ := trkH4y_Y_meas_bdd hT hm hκ (trkH4y_mollifier_toH2 hφ) hb hM0 hL0 hN
        hrange hC₀ hRef hn1 hn2
        (Z := Z) (hZ.mono fun ω h => trkH4y_isSol_toH2 h) ht hB hα hlam hq l hl
      exact ⟨C, fun _ => ⟨hm1, hC⟩⟩
    · exact ⟨0, fun h => absurd h hl⟩
  choose Cf hCf using hmain
  constructor
  · intro k hk
    by_cases hkn : k ≤ n
    · exact (hCf k hkn).1
    · have h0 : (fun r => trkH4_Yc φ m N b M0 T E k q α u Gfun mfun fIn W Z lam t r) =
          fun _ => 0 := by
        funext r; unfold trkH4_Yc; rw [dif_neg hkn]
      rw [h0]
      exact aestronglyMeasurable_const
  · refine ⟨∑ l ∈ Finset.range (n + 3), |Cf l|, fun k hk r hr => ?_⟩
    by_cases hkn : k ≤ n
    · have h1 := (hCf k hkn).2 r hr
      have h2 : |Cf k| ≤ ∑ l ∈ Finset.range (n + 3), |Cf l| :=
        Finset.single_le_sum (f := fun l => |Cf l|) (fun l _ => abs_nonneg _)
          (Finset.mem_range.2 (by omega))
      exact h1.trans (le_trans (le_abs_self _) h2)
    · have h0 : trkH4_Yc φ m N b M0 T E k q α u Gfun mfun fIn W Z lam t r = 0 := by
        unfold trkH4_Yc; rw [dif_neg hkn]
      rw [h0, abs_zero]
      exact Finset.sum_nonneg (fun l _ => abs_nonneg _)

/-- **Source integrability with the discharged `hYm`, `hYb`.** -/
theorem trkH4f_compInt_discharged {T C0 m κ : ℝ} (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    {φ : Pos → ℝ} (hφ : trkH4_Mollifier φ) {b M0 L0 : ℝ} (hb : 0 < b) (hM0 : 0 < M0)
    (hL0 : 2 * b + 1 < L0) {N : ℕ} {ν : ℝ} (hN : 2 ≤ N) (hrange : InRange L0 ν N)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase} {C₀' : ℝ} (hC₀ : 0 < C₀')
    (hRef : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ)
    {n : ℕ} (hn1 : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ)) (hn2 : (n : ℝ) ≤ (N : ℝ))
    {Z : Config n × Noise n → ℝ → Config n}
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkH4_IsSolN N ν T ω.1 ω.2 (Z ω))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ}
    (hB : trkH4_Backward ν t E u Gfun)
    {α : ℝ} (hα : α = 0 ∨ α = (trkH4_a N) ^ 2 ∨ α = -((trkH4_a N) ^ 2))
    {lam : ℝ → ℝ} (hlam : trkH4_lamODE lam T) {q : ℕ} (hq2 : 2 ≤ q)
    (C : ℝ) (hU : IntervalIntegrable (trkH4_U Gfun) volume 0 t)
    (hg1 : IntervalIntegrable (fun v => trkH4_gj m q 1 (lam T) Gfun v) volume 0 t)
    (hg2 : IntervalIntegrable (fun v => trkH4_gj m q 2 (lam T) Gfun v) volume 0 t) :
    ∀ (k' : ℕ) (hk' : k' ≤ n), IntervalIntegrable (fun v : ℝ => trkH4_compIntegrand C (N : ℝ) ν α
        (trkH4_a N) (trkH4_B b N) q (trkH4_U Gfun)
        (trkH4_gj m q 1 (lam T) Gfun) (trkH4_gj m q 2 (lam T) Gfun)
        (fun k'' r' => trkH4_Yc φ m N b M0 T E k'' q α u Gfun mfun fIn W Z lam t r')
        k' v) volume 0 t := by
  obtain ⟨hm, hb'⟩ := trkH4f_Yc_discharge hT hm hκ hφ hb hM0 hL0 hN hrange hC₀ hRef hn1 hn2
    hZ ht hB hα hlam (by omega : 1 ≤ q)
  exact trkH4f_compInt φ m N b M0 T E q hq2 C ν α u Gfun mfun fIn W Z lam t ht.1 hU hg1 hg2 hm hb'

end VPFPChaos.Tracking.H4.Close
