module

public import ChaosF.Section9.Proofs.LngAChain
public import ChaosF.Section9.Proofs.LngAMeet
public import ChaosF.Section3.Proofs.GtEdge

/-! # Conditional probability of a slow encounter (L10724–10812) -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical S3 S9
open scoped ENNReal

def lngA_slow_edge (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (N : ℕ) : Set (Phase × Phase) :=
  {p | ∃ u ∈ Icc 0 (2 * sc xT N),
    ‖(ref φ t₀ u p.1).1 - (ref φ t₀ u p.2).1‖ ≤ sc (10*eta + (xT + xf)) N ∧
    ‖(ref φ t₀ u p.1).2 - (ref φ t₀ u p.2).2‖ ≤ sc (10*eta + xVd) N}

lemma lngA_slow_symm {φ : ℝ → ℝ → Phase → Phase} {t₀ : ℝ} {N : ℕ} {x y : Phase}
    (h : (x,y) ∈ lngA_slow_edge φ t₀ N) : (y,x) ∈ lngA_slow_edge φ t₀ N := by
  obtain ⟨u,hu,hx,hv⟩ := h
  exact ⟨u,hu,(norm_sub_rev _ _).le.trans hx,(norm_sub_rev _ _).le.trans hv⟩

lemma lngA_slow_of_meets {N : ℕ} (hN : 1 ≤ N) (D : Block N) (P : Pm)
    (hκ : P.κ ≤ 1/100000) (i j : Fin N)
    (h : Meets D (P.Lv N * sc (xT + xf) N) (P.Lv N * sc xVd N) i j) :
    (D.γ 0 i,D.γ 0 j) ∈ lngA_slow_edge D.φ D.t₀ N := by
  obtain ⟨u,hu,hx,hv⟩ := h
  have hk : P.Lv N ≤ sc (10*eta) N := gt_sc_le _ _ N hN (by norm_num [eta]; linarith)
  refine ⟨u,hu,hx.trans ?_,hv.trans ?_⟩
  · rw [gt_sc_add (10*eta) (xT+xf) N hN]
    exact mul_le_mul_of_nonneg_right hk (gt_sc_pos _ _ hN).le
  · rw [gt_sc_add _ _ N hN]
    exact mul_le_mul_of_nonneg_right hk (gt_sc_pos _ _ hN).le

lemma lngA_slow_mass {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {N : ℕ} (hN : 1 ≤ N) (hs : sc xT N ≤ pad/6) {t₀ : ℝ} (ht : t₀ ∈ Icc 0 T) (z : Phase) :
    RepulsiveChaos.markLaw f t₀ {y | (z,y) ∈ lngA_slow_edge φ t₀ N} ≤
      ENNReal.ofReal (sp_meet_C Cf * sc (-1-1/40) N) := by
  let r := sc (10*eta + (xT+xf)) N
  let V := sc (10*eta + xVd) N
  have hrs : r ≤ V * sc xT N := by
    unfold r V
    rw [← gt_sc_add _ _ N hN]
    exact gt_sc_le _ _ N hN (by norm_num [xf,xVd,xT,eta])
  have h := lngA_meet_main T pad Cf cf f hf φ hφ N hN hs t₀ ht r V (gt_sc_pos _ _ hN) hrs z
  have hm : {y | (z,y) ∈ lngA_slow_edge φ t₀ N} ⊆ {y | (y,z) ∈ lngA_slow_edge φ t₀ N} := fun _ hy => lngA_slow_symm hy
  refine (measure_mono hm).trans (h.trans ?_)
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc (sp_meet_C Cf),mul_assoc (sp_meet_C Cf)]
  apply mul_le_mul_of_nonneg_left _ (sp_meet_C_pos _).le
  unfold r V
  rw [gt_sc_nat_mul,gt_sc_nat_mul,← gt_sc_add _ _ _ hN,← gt_sc_add _ _ _ hN]
  exact gt_sc_le _ _ N hN (by norm_num [xT,xf,xVd,eta])

end ChaosF.Proofs
