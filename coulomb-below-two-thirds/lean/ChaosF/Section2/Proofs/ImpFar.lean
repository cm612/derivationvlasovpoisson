module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section2.Proofs.ImpBias
public import ChaosF.Section2.Proofs.ImpInst
public import ChaosF.Section2.Proofs.ImpRow

/-! # Part F, Section 2: the far row bound (file ImpFar)

Helper prefix `if_`.  The far kernel `outForce χ ζ ε r`, with `r = r₀ = (pq)^{1/3}`, has rows bounded linearly in the
length of the interval: `‖∫_c^e outRow_i‖ ≤ C (e - c) r`.  The constant is uniform; the probability is `exp(-A p)`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open scoped ENNReal

/-- The far-row constant `5 (2 √((C₁+1) A) + 32 A)`. -/
noncomputable def if_Cfar (C1 A : ℝ) : ℝ := 5 * (2 * Real.sqrt ((C1 + 1) * A) + 32 * A)

/-- Algebra of the far row: the square-root term and the linear term are both bounded by `const · l · r`. -/
lemma if_arith {N : ℕ} (hN : 2 ≤ N) {q r p A l C1 V₀ : ℝ} (hq : q = (N : ℝ)⁻¹)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hA : 0 ≤ A) (hr3 : r ^ 3 = p * q) (hl : 0 ≤ l) (hC1 : 0 ≤ C1)
    (hV : V₀ = q ^ 2 * (C1 / r) * l ^ 2) :
    5 * (Real.sqrt (N * (4 * (V₀ + q ^ 2 * l ^ 2)) * (A * p)) + 2 * (16 * q / r ^ 2 * l) * (A * p))
      ≤ if_Cfar C1 A * l * r := by
  have hN0 : (0 : ℝ) < N := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hNq : (N : ℝ) * q = 1 := by rw [hq]; exact mul_inv_cancel₀ hN0.ne'
  have hqp : q * p = r ^ 3 := by rw [hr3]; ring
  have hX : (N : ℝ) * (4 * (V₀ + q ^ 2 * l ^ 2)) * (A * p) =
      4 * A * l ^ 2 * (C1 / r + 1) * ((N : ℝ) * q) * (q * p) := by
    rw [hV]; ring
  rw [hX, hNq, hqp, mul_one]
  have h1 : (C1 / r + 1) * r ^ 3 = C1 * r ^ 2 + r ^ 3 := by
    field_simp
  have h2 : r ^ 3 ≤ r ^ 2 := by nlinarith [sq_nonneg r]
  have hsqrt : Real.sqrt (4 * A * l ^ 2 * (C1 / r + 1) * r ^ 3) ≤ 2 * Real.sqrt ((C1 + 1) * A) * r * l := by
    have hCA : 0 ≤ (C1 + 1) * A := mul_nonneg (by linarith) hA
    rw [Real.sqrt_le_iff]
    refine ⟨mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hr0.le) hl, ?_⟩
    have hsq : (2 * Real.sqrt ((C1 + 1) * A) * r * l) ^ 2 = 4 * ((C1 + 1) * A) * r ^ 2 * l ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hCA]
      ring
    rw [hsq]
    calc 4 * A * l ^ 2 * (C1 / r + 1) * r ^ 3 = 4 * A * l ^ 2 * (C1 * r ^ 2 + r ^ 3) := by
          rw [← h1]; ring
      _ ≤ 4 * A * l ^ 2 * (C1 * r ^ 2 + r ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (mul_nonneg (by norm_num) hA) (sq_nonneg l))
      _ = 4 * ((C1 + 1) * A) * r ^ 2 * l ^ 2 := by ring
  have hlin : 2 * (16 * q / r ^ 2 * l) * (A * p) = 32 * A * l * r := by
    have e1 : 2 * (16 * q / r ^ 2 * l) * (A * p) = 32 * A * l * (q * p) / r ^ 2 := by ring
    rw [e1, hqp]
    field_simp
  rw [hlin]
  unfold if_Cfar
  nlinarith [hsqrt]

/-- **Far row, symmetric set.** For `r` with `ε ≤ r/16`, the centred far kernel `ii_Y` summed over the sources has
the bound `if_Cfar · (e - c) · r` on a set of probability `≥ 1 - 8 exp(-A p)`. -/
theorem if_far_gen {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {T pad Cf cf : ℝ} (hCf : 0 < Cf)
    {f : ℝ → Phase → ℝ} (hf : BaseData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {N : ℕ} (hN : 2 ≤ N)
    {ε r p A : ℝ} (hε : 0 < ε) (hr0 : 0 < r) (hr1 : r ≤ 1) (hA : 0 ≤ A) (hp : 0 ≤ p)
    (hr3 : r ^ 3 = p * charge N) (hQ : 1 ≤ A * p) (hlog : Real.log (6 * (N : ℝ)) ≤ A * p)
    (Kg : ℝ) (hKg : 0 ≤ Kg) (hKP : XsMeanProp Kg)
    {a c e : ℝ} (ha : a ∈ paddedWindow T pad) (hc : c ∈ paddedWindow T pad) (he : e ∈ paddedWindow T pad)
    (hce : c < e) {S : Set (Phase × Phase)} (hS : MeasurableSet S)
    (hsym : ∀ p : Phase × Phase, p ∈ S ↔ p.swap ∈ S) (Sf : Finset (Fin N)) :
    ∃ G : Set (Fin N → Phase), MeasurableSet G ∧
      Measure.pi (fun _ : Fin N => RepulsiveChaos.markLaw f a) Gᶜ ≤ ENNReal.ofReal (8 * Real.exp (-(A * p))) ∧
      ∀ Z ∈ G, ∀ i, ‖∑ k ∈ Sf.erase i, ii_Y (RepulsiveChaos.markLaw f a)
          (ic_W χ ζ ε r (charge N) φ a c e S) (Z i) (Z k)‖ ≤
            if_Cfar (4 * (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol))) A * (e - c) * r := by
  haveI hprob : IsProbabilityMeasure (RepulsiveChaos.markLaw f a) :=
    (dns_markLaw_facts hf.toDensData a ha).1
  have hN0 : (0 : ℝ) < N := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hq : 0 < charge N := by unfold charge; exact inv_pos.2 hN0
  have hce' : 0 < e - c := by linarith
  have hρ : 0 ≤ RepulsiveChaos.rhoBound Cf cf := RepulsiveChaos.rhoBound_nonneg hCf.le
  have hbv : 0 ≤ RepulsiveChaos.ballVol := by
    unfold RepulsiveChaos.ballVol
    exact measureReal_nonneg
  set C1 : ℝ := 4 * (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol)) with hC1def
  have hC1 : 0 ≤ C1 := by
    rw [hC1def]
    exact mul_nonneg (by norm_num) (mul_nonneg hρ (mul_nonneg (by norm_num) hbv))
  set V₀ : ℝ := charge N ^ 2 * (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol * (r / 4)⁻¹)) *
    |e - c| ^ 2 with hV₀def
  have hV0 : 0 ≤ V₀ := by
    rw [hV₀def]
    have hr4 : 0 ≤ (r / 4)⁻¹ := inv_nonneg.2 (div_nonneg hr0.le (by norm_num))
    exact mul_nonneg (mul_nonneg (sq_nonneg _)
      (mul_nonneg hρ (mul_nonneg (mul_nonneg (by norm_num) hbv) hr4))) (sq_nonneg _)
  have hVb : ∀ z : Phase, ∫ z', ‖im_UI χ ζ ε r (charge N) φ a c e z z'‖ ^ 2 ∂(RepulsiveChaos.markLaw f a) ≤ V₀ :=
    fun z => im_row_L2 hχ hζ hf hφ ha hc he hε hr0 hq.le z
  obtain ⟨G, hGm, hGmass, hGgood⟩ := ii_instance_gen hf hφ hχ hζ hε hr0 hq ha hc he hce hS hsym hV0 hVb hN Sf
    hQ hlog Kg hKg hKP
  refine ⟨G, hGm, hGmass, ?_⟩
  intro Z hZ i
  have h := (hGgood Z hZ).1 i
  have hV : V₀ = charge N ^ 2 * (C1 / r) * |e - c| ^ 2 := by
    rw [hV₀def, hC1def]
    ring
  have key := if_arith (N := N) hN (q := charge N) (r := r) (p := p) (A := A) (l := |e - c|) (C1 := C1)
    (V₀ := V₀) rfl hr0 hr1 hA hr3 (abs_nonneg _) hC1 hV
  unfold ii_W ii_Bq at h
  refine h.trans (key.trans (le_of_eq ?_))
  rw [abs_of_pos hce']

/-- **Far row, actual rows.** The time integral over `[c,e]` of the far outRow (with the bias), for `r` with
`ε ≤ r/16` and `q ≤ r`: bounded by `(if_Cfar + 2 C_b) (e - c) r`. -/
theorem if_far_row {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {T pad Cf cf : ℝ} (hCf : 0 < Cf)
    {f : ℝ → Phase → ℝ} (hf : BaseData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {N : ℕ} (hN : 2 ≤ N)
    {ε r p A : ℝ} (hε : 0 < ε) (hεr : ε ≤ r / 16) (hr0 : 0 < r) (hr1 : r ≤ 1) (hA : 0 ≤ A) (hp : 0 ≤ p)
    (hqr : charge N ≤ r)
    (hr3 : r ^ 3 = p * charge N) (hQ : 1 ≤ A * p) (hlog : Real.log (6 * (N : ℝ)) ≤ A * p)
    (Kg : ℝ) (hKg : 0 ≤ Kg) (hKP : XsMeanProp Kg)
    {a c e : ℝ} (ha : a ∈ paddedWindow T pad) (hc : c ∈ paddedWindow T pad) (he : e ∈ paddedWindow T pad)
    (hce : c < e) (Sf : Finset (Fin N)) :
    ∃ G : Set (Fin N → Phase), MeasurableSet G ∧
      Measure.pi (fun _ : Fin N => RepulsiveChaos.markLaw f a) Gᶜ ≤ ENNReal.ofReal (8 * Real.exp (-(A * p))) ∧
      ∀ Z ∈ G, ∀ i, ‖∫ u in c..e, outRow (outForce χ ζ ε r) f u (fun j => φ u a (Z j)) Sf i‖ ≤
        (if_Cfar (4 * (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol))) A +
          2 * (3 * RepulsiveChaos.ballVol * RepulsiveChaos.rhoBound Cf cf + 2 * Cf)) * (e - c) * r := by
  haveI hprob : IsProbabilityMeasure (RepulsiveChaos.markLaw f a) :=
    (dns_markLaw_facts hf.toDensData a ha).1
  have hN0 : (0 : ℝ) < N := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hce' : 0 < e - c := by linarith
  have hS : MeasurableSet (Set.univ : Set (Phase × Phase)) := MeasurableSet.univ
  obtain ⟨G, hGm, hGmass, hGgood⟩ := if_far_gen hχ hζ hCf hf hφ hN hε hr0 hr1 hA hp hr3 hQ hlog Kg hKg hKP
    ha hc he hce hS (fun p => by simp) Sf
  refine ⟨G, hGm, hGmass, ?_⟩
  intro Z hZ i
  have hsum := hGgood Z hZ i
  rw [ir_row_first hχ hζ hf hφ ha hc he hε hr0 N Z Sf i]
  have hbias := ib_bias hχ hζ hf hφ ha hc he hε hεr hr0 N hN (Z i)
  set Cb : ℝ := 3 * RepulsiveChaos.ballVol * RepulsiveChaos.rhoBound Cf cf + 2 * Cf with hCbdef
  set B : Pos := (∫ w, im_UI χ ζ ε r (charge N) φ a c e (Z i) w ∂(RepulsiveChaos.markLaw f a)) -
    ∫ u in c..e, ((N : ℝ) - 1)⁻¹ • E f u (φ u a (Z i)).1 with hBdef
  have hcard : ((Sf.erase i).card : ℝ) ≤ N := by
    exact_mod_cast ((Finset.card_le_univ _).trans (le_of_eq (Fintype.card_fin N)))
  have hC_b : 0 ≤ Cb := by
    have hρ : 0 ≤ RepulsiveChaos.rhoBound Cf cf := RepulsiveChaos.rhoBound_nonneg hCf.le
    have hbv : 0 ≤ RepulsiveChaos.ballVol := by
      unfold RepulsiveChaos.ballVol
      exact measureReal_nonneg
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hbv) hρ
    rw [hCbdef]
    linarith
  have hqr' : (N : ℝ)⁻¹ ≤ r := hqr
  have hcard_bias : ‖((Sf.erase i).card) • B‖ ≤ 2 * Cb * r * (e - c) := by
    refine (norm_nsmul_le).trans ?_
    have hmul : (N : ℝ) * (N : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hN0.ne'
    calc ((Sf.erase i).card : ℝ) * ‖B‖ ≤ (N : ℝ) * (Cb * (N : ℝ)⁻¹ * (r + (N : ℝ)⁻¹) * |e - c|) :=
          mul_le_mul hcard hbias (norm_nonneg _) hN0.le
      _ = Cb * (r + (N : ℝ)⁻¹) * |e - c| := by
          linear_combination (Cb * (r + (N : ℝ)⁻¹) * |e - c|) * hmul
      _ ≤ Cb * (2 * r) * |e - c| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hC_b) (abs_nonneg _)
      _ = 2 * Cb * r * (e - c) := by rw [abs_of_pos hce']; ring
  refine (norm_add_le _ _).trans ?_
  have hid : (if_Cfar (4 * (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol))) A +
      2 * Cb) * (e - c) * r = if_Cfar (4 * (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol))) A *
      (e - c) * r + 2 * Cb * r * (e - c) := by ring
  rw [hid]
  linarith

end ChaosF.Proofs
