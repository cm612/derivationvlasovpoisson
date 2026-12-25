module

public import ChaosF.Section9.Proofs.LngAMeet
public import ChaosF.Section9.Proofs.LngAChain

/-! # Scaled encounter edges for slow and secondary witnesses -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 MeasureTheory Set
open scoped ENNReal

def lngA_wedge (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (N : ℕ) (K x : ℝ) :
    Set (Phase × Phase) :=
  {p | ∃ u ∈ Icc 0 (2 * sc xT N),
    ‖(ref φ t₀ u p.1).1 - (ref φ t₀ u p.2).1‖ ≤ K * sc (xT + x) N ∧
    ‖(ref φ t₀ u p.1).2 - (ref φ t₀ u p.2).2‖ ≤ K * sc xVd N}

lemma lngA_wedge_symm {φ : ℝ → ℝ → Phase → Phase} {t₀ : ℝ} {N : ℕ} {K x : ℝ}
    {z y : Phase} (h : (z,y) ∈ lngA_wedge φ t₀ N K x) :
    (y,z) ∈ lngA_wedge φ t₀ N K x := by
  obtain ⟨u, hu, hx, hv⟩ := h
  exact ⟨u, hu, (norm_sub_rev _ _).le.trans hx, (norm_sub_rev _ _).le.trans hv⟩

lemma lngA_wedge_meas (T pad : ℝ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase)
    (hφ : ReferenceFlow T pad f φ) (hpad : 0 < pad) (hT : 0 < T)
    (t₀ : ℝ) (ht : t₀ ∈ Icc 0 T) (N : ℕ) (hH : 2 * sc xT N < pad) (K x : ℝ) :
    MeasurableSet (lngA_wedge φ t₀ N K x) :=
  lngA_meet_measurable T pad f φ hφ hpad hT t₀ ht N hH _ _

lemma lngA_wedge_mass {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {N : ℕ} (hN : 1 ≤ N) (hs : sc xT N ≤ pad / 6) {t₀ : ℝ} (ht : t₀ ∈ Icc 0 T)
    (z : Phase) (K x : ℝ) (hK : 0 < K) (hx : x ≤ xVd) :
    RepulsiveChaos.markLaw f t₀ {y | (z,y) ∈ lngA_wedge φ t₀ N K x} ≤
      ENNReal.ofReal (sp_meet_C Cf * K ^ 6 * sc (3 * xT + 2 * x + 4 * xVd) N) := by
  let r := K * sc (xT + x) N
  let V := K * sc xVd N
  have hr : 0 < r := mul_pos hK (gt_sc_pos _ _ hN)
  have hrs : r ≤ V * sc xT N := by
    unfold r V
    rw [mul_assoc, ← gt_sc_add _ _ N hN]
    exact mul_le_mul_of_nonneg_left (gt_sc_le _ _ N hN (by linarith)) hK.le
  have h := lngA_meet_main T pad Cf cf f hf φ hφ N hN hs t₀ ht r V hr hrs z
  have hsubset : {y | (z,y) ∈ lngA_wedge φ t₀ N K x} ⊆ {y | (y,z) ∈ lngA_wedge φ t₀ N K x} :=
    fun _ hy => lngA_wedge_symm hy
  refine (measure_mono hsubset).trans (h.trans ?_)
  have hscale : sc xT N * sc (xT + x) N ^ 2 * sc xVd N ^ 4 =
      sc (3 * xT + 2 * x + 4 * xVd) N := by
    rw [gt_sc_nat_mul, gt_sc_nat_mul, ← gt_sc_add _ _ N hN, ← gt_sc_add _ _ N hN]
    congr 1
    push_cast
    ring
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = sp_meet_C Cf * K ^ 6 * (sc xT N * sc (xT + x) N ^ 2 * sc xVd N ^ 4) := by
      unfold r V
      ring
    _ ≤ _ := by rw [hscale]

end ChaosF.Proofs
