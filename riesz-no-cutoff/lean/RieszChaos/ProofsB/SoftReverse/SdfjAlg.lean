module

public import RieszChaos.ProofsB.SoftReverse.SdfjPt

/-! # Algebra and pointwise facts for the comparison `F - G` (prefix `sdfj_`)

Abbreviations `Q_t = A_t + t`, `P_t = B_t + √d (A_t + t)`, `H_t = B_t + A_t + 1`; the pointwise
inequality `|F_t F_u - G_t G_u| ≤ 2c²(Q_t P_u + P_t H_u)`; measurability and boundedness of `F`, `G`. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open RieszChaos RieszChaos.ProofsB.SoftUniform

namespace RieszChaos.ProofsB

/-- `Q_t(p) = A_t(p) + t`. -/
noncomputable def sdfj_Q (d : ℝ) (Φ : ℝ → ℝ → Phase → Phase) (t : ℝ) (p : Phase × Phase) : ℝ :=
  sdfj_A d Φ t p + t

/-- `P_t(p) = B_t(p) + √d (A_t(p) + t)`. -/
noncomputable def sdfj_P (d : ℝ) (Φ : ℝ → ℝ → Phase → Phase) (t : ℝ) (p : Phase × Phase) : ℝ :=
  sdfj_B d Φ t p + Real.sqrt d * (sdfj_A d Φ t p + t)

/-- `H_t(p) = B_t(p) + A_t(p) + 1`. -/
noncomputable def sdfj_H (d : ℝ) (Φ : ℝ → ℝ → Phase → Phase) (t : ℝ) (p : Phase × Phase) : ℝ :=
  sdfj_B d Φ t p + sdfj_A d Φ t p + 1

lemma sdfj_E_nonneg (a d : ℝ) (hd : 0 < d) (x : Pos) : 0 ≤ sdyE a d x := by
  unfold sdyE
  exact Real.rpow_nonneg (le_trans hd.le (le_max_right _ _)) _

lemma sdfj_A_nonneg {d : ℝ} (Φ : ℝ → ℝ → Phase → Phase) (hd : 0 < d) {t : ℝ} (ht : 0 ≤ t)
    (p : Phase × Phase) : 0 ≤ sdfj_A d Φ t p :=
  intervalIntegral.integral_nonneg ht (fun r _ => sdfj_E_nonneg 2 d hd _)

lemma sdfj_B_nonneg {d : ℝ} (Φ : ℝ → ℝ → Phase → Phase) (hd : 0 < d) {t : ℝ} (ht : 0 ≤ t)
    (p : Phase × Phase) : 0 ≤ sdfj_B d Φ t p :=
  intervalIntegral.integral_nonneg ht (fun r _ => mul_nonneg hd.le (sdfj_E_nonneg 3 d hd _))

/-- Bounded-by-a-bounded-function criterion. -/
lemma sdfj_Bdd_of_le {f g : Phase × Phase → ℝ} (hm : Measurable f) (h : ∀ p, |f p| ≤ |g p|)
    (hg : sdfj_Bdd g) : sdfj_Bdd f := by
  obtain ⟨-, B, hB⟩ := hg
  exact ⟨hm, B, fun p => (h p).trans (hB p)⟩

/-- Measurability of `F` built from a globally measurable kernel `W0`. -/
lemma sdfj_meas_F0 (W0 : ℝ → Phase → Phase → ℝ)
    (hW0m : Measurable (fun q : ℝ × (Phase × Phase) => W0 q.1 q.2.1 q.2.2)) {t : ℝ} (ht : 0 ≤ t) :
    Measurable (sdfj_F W0 t) := by
  have hc : Measurable (fun q : ℝ × (Phase × Phase) => W0 (max 0 (min t q.1)) q.2.1 q.2.2) :=
    hW0m.comp ((measurable_const.max (measurable_const.min measurable_fst)).prodMk measurable_snd)
  have hc2 : Measurable (fun q : ℝ × (Phase × Phase) => W0 (max 0 (min t q.1)) q.2.2 q.2.1) :=
    hW0m.comp ((measurable_const.max (measurable_const.min measurable_fst)).prodMk
      ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd)))
  exact sdfj_meas_clamp (X := Phase × Phase) (fun r p => W0 r p.1 p.2 + W0 r p.2 p.1) ht
    (hc.add hc2)

/-- Pointwise algebra: `|F_t F_u - G_t G_u| ≤ 2c²(Q_t P_u + P_t H_u)` from the four bounds. -/
lemma sdfj_alg (Ft Fu Gt Gu Qt Pt Pu Ht Hu c : ℝ) (hc : 0 ≤ c) (hQt : 0 ≤ Qt) (hPt : 0 ≤ Pt)
    (hPu : 0 ≤ Pu) (h1 : |Ft| ≤ c * Qt) (h2 : |Fu| ≤ c * Hu) (h3 : |Ft - Gt| ≤ c * Pt)
    (h4 : |Fu - Gu| ≤ c * Pu) (h5 : Pu ≤ Hu) :
    |Ft * Fu - Gt * Gu| ≤ 2 * c ^ 2 * (Qt * Pu + Pt * Hu) := by
  have e : Ft * Fu - Gt * Gu = Ft * (Fu - Gu) + (Ft - Gt) * Fu - (Ft - Gt) * (Fu - Gu) := by ring
  have hcQ : 0 ≤ c * Qt := mul_nonneg hc hQt
  have hcP : 0 ≤ c * Pt := mul_nonneg hc hPt
  have hcPu : c * Pu ≤ c * Hu := mul_le_mul_of_nonneg_left h5 hc
  have a1 : |Ft * (Fu - Gu)| ≤ c * Qt * (c * Pu) := by
    rw [abs_mul]; exact mul_le_mul h1 h4 (abs_nonneg _) hcQ
  have a2 : |(Ft - Gt) * Fu| ≤ c * Pt * (c * Hu) := by
    rw [abs_mul]; exact mul_le_mul h3 h2 (abs_nonneg _) hcP
  have a3 : |(Ft - Gt) * (Fu - Gu)| ≤ c * Pt * (c * Hu) := by
    rw [abs_mul]
    exact (mul_le_mul h3 h4 (abs_nonneg _) hcP).trans (mul_le_mul_of_nonneg_left hcPu hcP)
  rw [e]
  have e2 : 2 * c ^ 2 * (Qt * Pu + Pt * Hu)
      = c * Qt * (c * Pu) + c * Pt * (c * Hu) + c * Pt * (c * Hu) + c ^ 2 * (Qt * Pu) := by ring
  have hpos : 0 ≤ c ^ 2 * (Qt * Pu) := mul_nonneg (sq_nonneg c) (mul_nonneg hQt hPu)
  calc |Ft * (Fu - Gu) + (Ft - Gt) * Fu - (Ft - Gt) * (Fu - Gu)|
      ≤ |Ft * (Fu - Gu) + (Ft - Gt) * Fu| + |(Ft - Gt) * (Fu - Gu)| := abs_sub _ _
    _ ≤ (|Ft * (Fu - Gu)| + |(Ft - Gt) * Fu|) + |(Ft - Gt) * (Fu - Gu)| := by
        linarith [abs_add_le (Ft * (Fu - Gu)) ((Ft - Gt) * Fu)]
    _ ≤ c * Qt * (c * Pu) + c * Pt * (c * Hu) + c * Pt * (c * Hu) := by linarith [a1, a2, a3]
    _ ≤ 2 * c ^ 2 * (Qt * Pu + Pt * Hu) := by linarith [e2, hpos]

end RieszChaos.ProofsB
