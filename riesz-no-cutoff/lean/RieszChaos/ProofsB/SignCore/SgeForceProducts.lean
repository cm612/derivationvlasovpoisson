module

public import RieszChaos.ProofsB.S5.ForceDeriv.S5ForceDerivUniform04
public import RieszChaos.ProofsB.SignCore.SgeForceSnd

/-! # Constants independent of the particle count and prediction radius
Adapted from the corresponding S5 force derivative estimates. -/
@[expose] public section
namespace RieszChaos.ProofsB
open Finset Filter MeasureTheory Set
open scoped Real Topology BigOperators ContDiff InnerProductSpace

lemma sge_WBu_r (row : ScalesRow) (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    {α : ℝ} (hα : 0 < α) :
    ∃ Cr : ℕ → ℝ, (∀ k, 0 ≤ Cr k) ∧
    ∀ {N : ℕ}, 1 ≤ N → ∀ {lval : ℝ}, 0 < lval → lval ≤ signH row N → ∀ {p : Phase}, p.1 ≠ 0 →
      predictionRadius row N lval p.2 ≤ ‖p.1‖ →
      ‖p.1‖ ≤ 2 * predictionRadius row N lval p.2 →
      WBu p (predictionRadius row N lval p.2) (signH row N) 0 Cr
        (fun q : Phase => ‖q.1‖ / predictionRadius row N lval q.2) := by
  choose Cnum hCnum0 hCnum using WBu_norm_fst (α := α) hα
  choose Crad hCrad0 hCrad using sge_WBu_predictionRadius_snd row hrow hd
  let Cg : ℕ → ℝ := fun j => |∏ i ∈ Finset.range j, ((-(((1 : ℕ) : ℝ))) - (i : ℝ))|
  let Cinv : ℕ → ℝ := fun k =>
    if k = 0 then 1
    else ∑ part : OrderedFinpartition k,
      Cg part.length * ∏ i : Fin part.length, Crad (part.partSize i)
  have hCg0 : ∀ j, 0 ≤ Cg j := fun j => abs_nonneg _
  have hCinv0 : ∀ k, 0 ≤ Cinv k := by
    intro k; unfold Cinv
    by_cases hk : k = 0
    · simp [hk]
    · simp only [hk, ite_false]
      refine Finset.sum_nonneg ?_
      intro part _
      exact mul_nonneg (hCg0 _) (Finset.prod_nonneg (fun i _ => hCrad0 _))
  let Ctot : ℕ → ℝ := fun k =>
    ∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℝ) * Cnum i * Cinv (k - i)
  have hCtot0 : ∀ k, 0 ≤ Ctot k := by
    intro k; refine Finset.sum_nonneg ?_; intro i _
    exact mul_nonneg (mul_nonneg (by positivity) (hCnum0 i)) (hCinv0 (k - i))
  refine ⟨Ctot, hCtot0, ?_⟩
  intro N hN lval hl hlh p hp hBY hY2B
  have hB0 : 0 < predictionRadius row N lval p.2 := predictionRadius_pos row hN hl p.2
  have hB1 : predictionRadius row N lval p.2 ≤ 1 := by
    have h1 := predictionRadius_le_signH (row := row) hd hN hl hlh p.2
    have h2 := signH_le_one'' row hrow hN
    linarith
  have hh : 0 < signH row N := signH_pos'' row hN
  have hnum : WBu p (predictionRadius row N lval p.2) (signH row N) (-1) Cnum
      (fun q : Phase => ‖q.1‖) :=
    hCnum hp hh hB0 hB1 hBY hY2B
  have hrad : WBu p (predictionRadius row N lval p.2) (signH row N) (-1) Crad
      (fun q : Phase => predictionRadius row N lval q.2) := hCrad hN hl hlh (p := p) hp
  have hinv0 := WBu.invPow (m := 1) le_rfl (p := p) (B := predictionRadius row N lval p.2)
    (h := signH row N) (Cf := Crad) hrad rfl
    (fun q => predictionRadius_pos row hN hl q.2)
  change WBu p (predictionRadius row N lval p.2) (signH row N) ((1 : ℕ) : ℝ) Cinv
    (fun q => (predictionRadius row N lval q.2) ^ (-(((1 : ℕ) : ℝ)))) at hinv0
  have hinv : WBu p (predictionRadius row N lval p.2) (signH row N) ((1 : ℕ) : ℝ) Cinv
      (fun q : Phase => (predictionRadius row N lval q.2)⁻¹) := by
    refine WBu.congr hinv0 (fun q => ?_)
    rw [show (-((1 : ℕ) : ℝ)) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
  have hprod := WBu.smul hnum hinv
  have hprod0 : WBu p (predictionRadius row N lval p.2) (signH row N) 0 Ctot
      (fun q : Phase => ‖q.1‖ • (predictionRadius row N lval q.2)⁻¹) := by
    have hexp : (-1 : ℝ) + ((1 : ℕ) : ℝ) = 0 := by norm_num
    rw [hexp] at hprod
    simpa [Ctot] using hprod
  refine WBu.congr hprod0 (fun q => ?_)
  rw [div_eq_mul_inv]
  rfl

lemma sge_WBu_predictionQL_kernel {α : ℝ} (hα : IsRieszExponent α)
    (row : ScalesRow) (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1) :
    ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧
    ∀ {N : ℕ}, 1 ≤ N → ∀ {lval : ℝ}, 0 < lval → lval ≤ signH row N → ∀ {p : Phase}, p.1 ≠ 0 →
      predictionRadius row N lval p.2 ≤ ‖p.1‖ →
      WBu p (predictionRadius row N lval p.2) (signH row N) α C
        (fun q : Phase => predictionQL row N lval q.2 (rieszKernel α q.1)) := by
  choose CQ hCQ0 hCQ using sge_WBu_predictionQL_snd row hrow hd
  choose CK hCK0 hCK using WBu_kernel_fst (α := α) hα.pos
  let L : (Pos →L[ℝ] Pos) →L[ℝ] Pos →L[ℝ] Pos :=
    (ContinuousLinearMap.apply ℝ Pos).flip
  let Cnew : ℕ → ℝ := fun k => ‖L‖ * ∑ i ∈ Finset.range (k + 1),
    (Nat.choose k i : ℝ) * CQ i * CK (k - i)
  have hCnew0 : ∀ k, 0 ≤ Cnew k := by
    intro k; refine mul_nonneg (norm_nonneg L) ?_
    refine Finset.sum_nonneg ?_; intro i _
    exact mul_nonneg (mul_nonneg (by positivity) (hCQ0 i)) (hCK0 (k - i))
  refine ⟨Cnew, hCnew0, ?_⟩
  intro N hN lval hl hlh p hp hBY
  have hB0 : 0 < predictionRadius row N lval p.2 := predictionRadius_pos row hN hl p.2
  have hB1 : predictionRadius row N lval p.2 ≤ 1 := by
    have h1 := predictionRadius_le_signH (row := row) hd hN hl hlh p.2
    have h2 := signH_le_one'' row hrow hN
    linarith
  have hh : 0 < signH row N := signH_pos'' row hN
  have hQ := hCQ hN hl hlh (p := p) hp
  have hK := hCK (p := p) (B := predictionRadius row N lval p.2)
    (h := signH row N) hp hh hB0 hB1 hBY
  have hbil := WBu.bilinear L hQ hK
  have hbil' : WBu p (predictionRadius row N lval p.2) (signH row N) α Cnew
      (fun q : Phase => L (predictionQL row N lval q.2) (rieszKernel α q.1)) := by
    have htmp : WBu p (predictionRadius row N lval p.2) (signH row N) (0 + α)
        (fun k => ‖L‖ * ∑ i ∈ Finset.range (k + 1),
          (Nat.choose k i : ℝ) * CQ i * CK (k - i))
        (fun q : Phase => L (predictionQL row N lval q.2) (rieszKernel α q.1)) := hbil
    rw [zero_add] at htmp
    exact htmp
  refine WBu.congr hbil' (fun q => ?_)
  simp [L]

lemma sge_WBu_predictionQGammaCurl {α : ℝ} (hα : IsRieszExponent α)
    (row : ScalesRow) (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1) :
    ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧
    ∀ {N : ℕ}, 1 ≤ N → ∀ {lval : ℝ}, 0 < lval → lval ≤ signH row N → ∀ {p : Phase}, p.1 ≠ 0 →
      predictionRadius row N lval p.2 ≤ ‖p.1‖ →
      WBu p (predictionRadius row N lval p.2) (signH row N) α C
        (fun q : Phase =>
          predictionQAlpha row N lval q.2 • rieszKernel α q.1 -
            predictionQL row N lval q.2 (rieszKernel α q.1)) := by
  choose CA hCA0 hCA using sge_WBu_predictionQAlpha_snd row hrow hd
  choose CK hCK0 hCK using WBu_kernel_fst (α := α) hα.pos
  choose CQL hCQL0 hCQL using
    sge_WBu_predictionQL_kernel hα row hrow hd
  let C1 : ℕ → ℝ := fun k => ∑ i ∈ Finset.range (k + 1),
    (Nat.choose k i : ℝ) * CA i * CK (k - i)
  let C : ℕ → ℝ := fun k => C1 k + CQL k
  have hC10 : ∀ k, 0 ≤ C1 k := by
    intro k; refine Finset.sum_nonneg ?_; intro i _
    exact mul_nonneg (mul_nonneg (by positivity) (hCA0 i)) (hCK0 (k - i))
  have hC0 : ∀ k, 0 ≤ C k := fun k => add_nonneg (hC10 k) (hCQL0 k)
  refine ⟨C, hC0, ?_⟩
  intro N hN lval hl hlh p hp hBY
  have hB0 : 0 < predictionRadius row N lval p.2 := predictionRadius_pos row hN hl p.2
  have hB1 : predictionRadius row N lval p.2 ≤ 1 := by
    have h1 := predictionRadius_le_signH (row := row) hd hN hl hlh p.2
    have h2 := signH_le_one'' row hrow hN
    linarith
  have hh : 0 < signH row N := signH_pos'' row hN
  have hA := hCA hN hl hlh (p := p) hp
  have hK := hCK (p := p) (B := predictionRadius row N lval p.2)
    (h := signH row N) hp hh hB0 hB1 hBY
  have ht1 := WBu.smul hA hK
  have ht1' : WBu p (predictionRadius row N lval p.2) (signH row N) α C1
      (fun q : Phase => predictionQAlpha row N lval q.2 • rieszKernel α q.1) := by
    have htmp : WBu p (predictionRadius row N lval p.2) (signH row N) (0 + α) C1
        (fun q : Phase => predictionQAlpha row N lval q.2 • rieszKernel α q.1) := ht1
    rwa [zero_add] at htmp
  have ht2 := hCQL hN hl hlh (p := p) hp hBY
  have hsub := WBu.sub ht1' ht2
  change WBu p (predictionRadius row N lval p.2) (signH row N) α C
    (fun q : Phase =>
      predictionQAlpha row N lval q.2 • rieszKernel α q.1 -
        predictionQL row N lval q.2 (rieszKernel α q.1)) at hsub
  exact hsub

#print axioms sge_WBu_r
#print axioms sge_WBu_predictionQL_kernel
#print axioms sge_WBu_predictionQGammaCurl

end RieszChaos.ProofsB
