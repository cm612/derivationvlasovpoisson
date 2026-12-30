module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section2.Proofs.ExtInst

/-! # Part F, Section 9: instantaneous absolute rows at two cutoffs (L11192–11208) -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open scoped ENNReal

/-- Absolute row concentration at cutoff `D`, with threshold set by a smaller scale `d`. -/
theorem omi_abs_event {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad Cf cf f)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ)
    {ε d D : ℝ} (hε : 0 < ε) (hd : 0 < d) (hdD : d ≤ D) (hD1 : D ≤ 1)
    {N : ℕ} (hN : 2 ≤ N) {a L : ℝ} (ha : 0 ≤ a) (hL : 0 ≤ L)
    (hp1 : 1 ≤ likelihoodScale N) (hdpq : d ^ 3 ≤ likelihoodScale N * charge N)
    (hlogN : Real.log (6 * (N : ℝ)) ≤ L * likelihoodScale N) (S : Finset (Fin N)) :
    ∃ G : Set (Config N), SampleGood a 1 (productLaw f t N) G ∧ ∀ Z ∈ G, ∀ i : Fin N,
      ‖∑ k ∈ S.erase i, xt_abs χ ζ ε D (charge N) (RepulsiveChaos.markLaw f t) xt_unit
          (Z i).1 (Z k)‖ ≤
        Real.sqrt 3 * (Real.sqrt (2 * xt_K Cf cf * (a + L)) +
          2 / 3 * (32 + xt_C1 Cf cf) * (a + L)) * (likelihoodScale N * charge N / d ^ 2) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hD : 0 < D := hd.trans_le hdD
  haveI : IsProbabilityMeasure (RepulsiveChaos.markLaw f t) :=
    (dns_markLaw_facts hf.toDensData t ht).1
  set μ := RepulsiveChaos.markLaw f t with hμ
  have hNpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hq : charge (n + 1) = ((n + 1 : ℕ) : ℝ)⁻¹ := rfl
  have hqpos : 0 < charge (n + 1) := by rw [hq]; exact inv_pos.mpr hNpos
  have hNq : ((n + 1 : ℕ) : ℝ) * charge (n + 1) = 1 := by
    rw [hq]; exact mul_inv_cancel₀ hNpos.ne'
  have hrb : 0 ≤ RepulsiveChaos.rhoBound Cf cf := RepulsiveChaos.rhoBound_nonneg hf.C_pos.le
  have hBv : 0 ≤ RepulsiveChaos.ballVol := by
    unfold RepulsiveChaos.ballVol
    exact measureReal_nonneg
  have hC1nn : 0 ≤ xt_C1 Cf cf := by
    unfold xt_C1
    have := mul_nonneg hrb (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hBv)
    linarith
  have hKnn : 0 ≤ xt_K Cf cf := by
    unfold xt_K
    have h1 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 24) hrb) hBv
    have h2 : 0 ≤ (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1) ^ 2 :=
      sq_nonneg _
    linarith
  have hpos_p : 0 < likelihoodScale (n + 1) := by linarith
  set p := likelihoodScale (n + 1) with hp
  set q := charge (n + 1) with hqdef
  set τ : ℝ := a * p + Real.log (6 * ((n + 1 : ℕ) : ℝ)) with hτ
  have hN2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hN
  have hlog0 : 0 ≤ Real.log (6 * ((n + 1 : ℕ) : ℝ)) := Real.log_nonneg (by linarith)
  have hτ0 : 0 ≤ τ := by
    have := mul_nonneg ha hpos_p.le
    linarith
  have hb : 0 < (32 + xt_C1 Cf cf) * q / d ^ 2 :=
    div_pos (mul_pos (by linarith) hqpos) (pow_pos hd 2)
  have hV : 0 ≤ xt_K Cf cf * q ^ 2 / d := div_nonneg (mul_nonneg hKnn (sq_nonneg q)) hd.le
  have hYb : ∀ x z, ‖xt_abs χ ζ ε D q μ xt_unit x z‖ ≤ (32 + xt_C1 Cf cf) * q / d ^ 2 := by
    intro x z
    calc
      _ ≤ (16 + xt_C1 Cf cf) * q / D ^ 2 :=
        xt_abs_bound hf ht hχ hζ hε hD hD1 hqpos.le x z
      _ ≤ (16 + xt_C1 Cf cf) * q / d ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (pow_pos hd 2)
          (pow_le_pow_left₀ hd.le hdD 2)
      _ ≤ (32 + xt_C1 Cf cf) * q / d ^ 2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg d)
        exact mul_le_mul_of_nonneg_right (by linarith) hqpos.le
  have hYv : ∀ x, ∫ z, ‖xt_abs χ ζ ε D q μ xt_unit x z‖ ^ 2 ∂μ ≤ xt_K Cf cf * q ^ 2 / d := by
    intro x
    exact (xt_abs_var hf ht hχ hζ hε hD hD1 hqpos.le x).trans
      (div_le_div_of_nonneg_left (by positivity) hd hdD)
  have hYm : ∀ x, Measurable (xt_abs χ ζ ε D q μ xt_unit x) := fun x =>
    xt_slice_meas (xt_abs χ ζ ε D q μ xt_unit) (xt_abs_joint (d := D) (q := q) hχ hζ hε μ xt_unit) x
  obtain ⟨G, hGm, hGmeas, hGgood⟩ := xt_row_generic (n := n) μ (xt_abs χ ζ ε D q μ xt_unit)
    (xt_abs_joint (d := D) (q := q) hχ hζ hε μ xt_unit) hYm (fun x => xt_abs_int (q := q) hχ hζ hε hD μ x)
    (fun x => xt_abs_centred (q := q) hχ hζ hε hD μ x) hb hV hYb hYv hτ0 S
  have hmass : ∑ _i : Fin (n + 1), ENNReal.ofReal (6 * Real.exp (-τ)) =
      ENNReal.ofReal (1 * Real.exp (-a * p)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [hτ, neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log (by positivity),
      neg_mul, one_mul, Real.exp_neg]
    field_simp
  refine ⟨G, ⟨hGm, ?_⟩, ?_⟩
  · show Measure.pi (fun _ : Fin (n + 1) => μ) Gᶜ ≤ _
    exact hGmeas.trans (le_of_eq hmass)
  · intro Z hZ i
    have hsrc := hGgood Z hZ i
    rw [Finset.filter_ne'] at hsrc
    have hT : τ ≤ (a + L) * p := by
      have hsplit' : (a + L) * p = a * p + L * p := by ring
      rw [hτ, hsplit']
      linarith
    have hthr := xt_thr_le_real (n := n) (N := n + 1) (by push_cast; linarith)
      (K := xt_K Cf cf) (C1 := xt_C1 Cf cf) (T₁ := a + L) (p := p) (q := q) (d := d) (T := τ)
      hKnn hC1nn (by linarith) hpos_p.le hqpos.le hNq hd hdpq hτ0 hT
    linarith [hsrc.le, hthr]

/-- The norm of the encoded row is the absolute deviation of the real row from its mean. -/
lemma omi_abs_sum {N : ℕ} (χ ζ : ℝ → ℝ) (ε D q : ℝ) (μ : Measure Phase)
    (Z : Config N) (S : Finset (Fin N)) (i : Fin N) :
    ‖∑ k ∈ S.erase i, xt_abs χ ζ ε D q μ xt_unit (Z i).1 (Z k)‖ =
      |(∑ k ∈ S.erase i, q * ‖outForce χ ζ ε D ((Z i).1 - (Z k).1)‖) -
        ((S.erase i).card : ℝ) *
          (∫ w : Phase, q * ‖outForce χ ζ ε D ((Z i).1 - w.1)‖ ∂μ)| := by
  unfold xt_abs
  rw [← Finset.sum_smul, norm_smul, xt_unit_norm, mul_one, Real.norm_eq_abs,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]

#print axioms omi_abs_event
#print axioms omi_abs_sum

end ChaosF.Proofs
