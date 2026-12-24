module

public import ChaosF.Section3.Proofs.GtChain
public import ChaosF.Section3.Proofs.GtOmitAMean

/-! # Pair chains: the expected counts (helper for `GtOmitB`)

`ggpE S Rg Rc Rd m` is the event of a chain of `m` edges (`m + 1` marks): the first mark lies in
`S`, and the edges follow `gg_pairRel`: `Rg` for the first `l` edges, `Rc` for the edge `l`, `Rg` for
the next `n'` edges, and `Rd` for the last edge, where `l + n' + 2 = m`.  The union runs over the
admissible `l` (with `l + 2 ≤ m`). -/

@[expose] public section

open MeasureTheory Set Classical Filter Topology
open scoped ENNReal

namespace ChaosF.Proofs

/-- The pair-chain event of `m` edges, a union over the splits `l + n' + 2 = m`. -/
def ggpE {Phase : Type*} (S : Set Phase) (Rg Rc Rd : Set (Phase × Phase)) (m : ℕ) :
    Set (Fin (m + 1) → Phase) :=
  ⋃ l ∈ (Finset.range (m + 1)).filter (fun l => l + 2 ≤ m),
    {y | y 0 ∈ S ∧ ∀ u : Fin m, (y u.castSucc, y u.succ) ∈ gg_pairRel Rg Rc Rd l (m - l - 2) u}

lemma ggp_mem {Phase : Type*} (S : Set Phase) (Rg Rc Rd : Set (Phase × Phase)) (l n : ℕ)
    (y : Fin (l + n + 2 + 1) → Phase) (h0 : y 0 ∈ S)
    (h : ∀ u : Fin (l + n + 2), (y u.castSucc, y u.succ) ∈ gg_pairRel Rg Rc Rd l n u) :
    y ∈ ggpE S Rg Rc Rd (l + n + 2) := by
  unfold ggpE
  rw [Set.mem_iUnion₂]
  refine ⟨l, ?_, ?_⟩
  · rw [Finset.mem_filter, Finset.mem_range]
    omega
  · have e : l + n + 2 - l - 2 = n := by omega
    simp only [Set.mem_setOf_eq, e]
    exact ⟨h0, h⟩

lemma ggp_empty {Phase : Type*} (S : Set Phase) (Rg Rc Rd : Set (Phase × Phase)) (m : ℕ) (hm : m < 2) :
    ggpE S Rg Rc Rd m = ∅ := by
  have hF : (Finset.range (m + 1)).filter (fun l => l + 2 ≤ m) = ∅ := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
    omega
  unfold ggpE
  rw [hF]
  simp

/-- The measure of the pair-chain event, with the product measure over `m + 1` marks. -/
lemma ggp_measure {Phase : Type*} [MeasurableSpace Phase] (μ : Measure Phase) [IsProbabilityMeasure μ]
    (S : Set Phase) (hS : MeasurableSet S) (Rg Rc Rd : Set (Phase × Phase))
    (hRg : MeasurableSet Rg) (hRc : MeasurableSet Rc) (hRd : MeasurableSet Rd)
    (ql qc qd : ℝ≥0∞) (hg : ∀ z, μ {y | (z, y) ∈ Rg} ≤ ql) (hc : ∀ z, μ {y | (z, y) ∈ Rc} ≤ qc)
    (hd : ∀ z, μ {y | (z, y) ∈ Rd} ≤ qd) (m : ℕ) :
    Measure.pi (fun _ : Fin (m + 1) => μ) (ggpE S Rg Rc Rd m)
      ≤ ((m + 1 : ℕ) : ℝ≥0∞) * (μ S * (ql ^ (m - 2) * (qc * qd))) := by
  unfold ggpE
  refine (measure_biUnion_finset_le _ _).trans ?_
  have hterm : ∀ l ∈ (Finset.range (m + 1)).filter (fun l => l + 2 ≤ m),
      Measure.pi (fun _ : Fin (m + 1) => μ)
        {y : Fin (m + 1) → Phase | y 0 ∈ S ∧ ∀ u : Fin m,
          (y u.castSucc, y u.succ) ∈ gg_pairRel Rg Rc Rd l (m - l - 2) u}
        ≤ μ S * (ql ^ (m - 2) * (qc * qd)) := by
    intro l hl
    have hlm : l + 2 ≤ m := (Finset.mem_filter.1 hl).2
    obtain ⟨n, rfl⟩ : ∃ n, m = l + n + 2 := ⟨m - l - 2, by omega⟩
    have e : l + n + 2 - l - 2 = n := by omega
    have e2 : l + n + 2 - 2 = l + n := by omega
    simp only [e, e2]
    have h := gg_pair_mean μ l n S hS Rg Rc Rd hRg hRc hRd ql qc qd hg hc hd
    refine h.trans (le_of_eq ?_)
    rw [gg_pair_prod]
    ring
  calc ∑ l ∈ (Finset.range (m + 1)).filter (fun l => l + 2 ≤ m),
        Measure.pi (fun _ : Fin (m + 1) => μ)
          {y : Fin (m + 1) → Phase | y 0 ∈ S ∧ ∀ u : Fin m,
            (y u.castSucc, y u.succ) ∈ gg_pairRel Rg Rc Rd l (m - l - 2) u}
      ≤ ∑ _l ∈ (Finset.range (m + 1)).filter (fun l => l + 2 ≤ m), μ S * (ql ^ (m - 2) * (qc * qd)) :=
        Finset.sum_le_sum hterm
    _ = ((Finset.range (m + 1)).filter (fun l => l + 2 ≤ m)).card • (μ S * (ql ^ (m - 2) * (qc * qd))) :=
        Finset.sum_const _
    _ = ((Finset.range (m + 1)).filter (fun l => l + 2 ≤ m)).card * (μ S * (ql ^ (m - 2) * (qc * qd))) :=
        nsmul_eq_mul _ _
    _ ≤ ((m + 1 : ℕ) : ℝ≥0∞) * (μ S * (ql ^ (m - 2) * (qc * qd))) := by
        have hcard : ((Finset.range (m + 1)).filter (fun l => l + 2 ≤ m)).card ≤ m + 1 :=
          (Finset.card_filter_le _ _).trans (Finset.card_range _).le
        gcongr


/-- The term bound: `N^(m+1)` times the probability of the pair-chain event of `m` edges. -/
lemma ggp_term {Phase : Type*} [MeasurableSpace Phase] (N : ℕ) (hN : 1 ≤ N) (μ : Measure Phase)
    [IsProbabilityMeasure μ] (S : Set Phase) (hS : MeasurableSet S) (Rg Rc Rd : Set (Phase × Phase))
    (hRg : MeasurableSet Rg) (hRc : MeasurableSet Rc) (hRd : MeasurableSet Rd)
    (A CL ρ₁ ρ₂ e K0 : ℝ) (hA : 0 ≤ A) (hCL : 0 ≤ CL) (hK0 : 0 ≤ K0)
    (hμS : μ S ≤ ENNReal.ofReal A)
    (hg : ∀ z : Phase, μ {y | (z, y) ∈ Rg} ≤ ENNReal.ofReal (CL * (N : ℝ) ^ (-1 - 1 / 25 : ℝ)))
    (hc : ∀ z : Phase, μ {y | (z, y) ∈ Rc} ≤ ENNReal.ofReal ((N : ℝ) ^ (ρ₁ - 1)))
    (hd : ∀ z : Phase, μ {y | (z, y) ∈ Rd} ≤ ENNReal.ofReal ((N : ℝ) ^ (ρ₂ - 1)))
    (hAN : A * N ≤ K0 * (N : ℝ) ^ e) (m : ℕ) :
    (N : ℝ) ^ (m + 1) * (Measure.pi (fun _ : Fin (m + 1) => μ) (ggpE S Rg Rc Rd m)).toReal
      ≤ ((m : ℝ) + 1) * (K0 * ((max 1 CL) ^ m * (N : ℝ) ^ (e + ρ₁ + ρ₂))) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  have hQ1 : (1 : ℝ) ≤ max 1 CL := le_max_left _ _
  have hQ0 : 0 ≤ max 1 CL := le_trans zero_le_one hQ1
  have hEpos : 0 ≤ (N : ℝ) ^ (e + ρ₁ + ρ₂) := Real.rpow_nonneg hNpos.le _
  have hRHS0 : 0 ≤ K0 * ((max 1 CL) ^ m * (N : ℝ) ^ (e + ρ₁ + ρ₂)) :=
    mul_nonneg hK0 (mul_nonneg (pow_nonneg hQ0 m) hEpos)
  by_cases hm : m < 2
  · rw [ggp_empty S Rg Rc Rd m hm, measure_empty, ENNReal.toReal_zero, mul_zero]
    exact mul_nonneg (by positivity) hRHS0
  obtain ⟨p, rfl⟩ : ∃ p, m = p + 2 := ⟨m - 2, by omega⟩
  have hX0 : 0 ≤ CL * (N : ℝ) ^ (-1 - 1 / 25 : ℝ) := mul_nonneg hCL (Real.rpow_nonneg hNpos.le _)
  have hYc0 : 0 ≤ (N : ℝ) ^ (ρ₁ - 1) := Real.rpow_nonneg hNpos.le _
  have hYd0 : 0 ≤ (N : ℝ) ^ (ρ₂ - 1) := Real.rpow_nonneg hNpos.le _
  set X := CL * (N : ℝ) ^ (-1 - 1 / 25 : ℝ) with hXdef
  set Yc := (N : ℝ) ^ (ρ₁ - 1) with hYcdef
  set Yd := (N : ℝ) ^ (ρ₂ - 1) with hYddef
  have hR0 : 0 ≤ ((p + 2 + 1 : ℕ) : ℝ) * (A * (X ^ p * (Yc * Yd))) :=
    mul_nonneg (by positivity) (mul_nonneg hA (mul_nonneg (pow_nonneg hX0 p) (mul_nonneg hYc0 hYd0)))
  have hmeas := ggp_measure μ S hS Rg Rc Rd hRg hRc hRd (ENNReal.ofReal X) (ENNReal.ofReal Yc)
    (ENNReal.ofReal Yd) hg hc hd (p + 2)
  have hfin : Measure.pi (fun _ : Fin (p + 2 + 1) => μ) (ggpE S Rg Rc Rd (p + 2))
      ≤ ENNReal.ofReal (((p + 2 + 1 : ℕ) : ℝ) * (A * (X ^ p * (Yc * Yd)))) := by
    refine hmeas.trans ?_
    rw [show p + 2 - 2 = p by omega]
    have hRHS : ENNReal.ofReal (((p + 2 + 1 : ℕ) : ℝ) * (A * (X ^ p * (Yc * Yd))))
        = ((p + 2 + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal A * (ENNReal.ofReal X ^ p *
            (ENNReal.ofReal Yc * ENNReal.ofReal Yd))) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_mul hA,
        ENNReal.ofReal_mul (pow_nonneg hX0 p), ENNReal.ofReal_pow hX0]
      rw [ENNReal.ofReal_mul hYc0]
    rw [hRHS]
    gcongr
  have hmeas_real := ENNReal.toReal_le_of_le_ofReal hR0 hfin
  have hNp3 : (0 : ℝ) ≤ (N : ℝ) ^ (p + 2 + 1) := pow_nonneg hNpos.le _
  have hXle : X ≤ CL * (N : ℝ)⁻¹ := by
    rw [hXdef]
    apply mul_le_mul_of_nonneg_left _ hCL
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hXp : X ^ p ≤ (CL * (N : ℝ)⁻¹) ^ p := pow_le_pow_left₀ hX0 hXle p
  have hYY : Yc * Yd * (N : ℝ) ^ 2 = (N : ℝ) ^ (ρ₁ + ρ₂) := by
    rw [hYcdef, hYddef, ← Real.rpow_natCast, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
    congr 1
    push_cast
    ring
  have hYY2 : (N : ℝ) ^ 2 * (Yc * Yd) = (N : ℝ) ^ (ρ₁ + ρ₂) := by rw [← hYY]; ring
  have hE : (N : ℝ) ^ (e + ρ₁ + ρ₂) = (N : ℝ) ^ e * (N : ℝ) ^ (ρ₁ + ρ₂) := by
    rw [show e + ρ₁ + ρ₂ = e + (ρ₁ + ρ₂) by ring, Real.rpow_add hNpos]
  have hinv : (N : ℝ) ^ (p + 2 + 1) * ((N : ℝ)⁻¹) ^ p = (N : ℝ) ^ 3 := by
    have h1 : (N : ℝ) ^ p * ((N : ℝ)⁻¹) ^ p = 1 := by rw [← mul_pow, mul_inv_cancel₀ hN0, one_pow]
    rw [show (N : ℝ) ^ (p + 2 + 1) * ((N : ℝ)⁻¹) ^ p = (N : ℝ) ^ 3 * ((N : ℝ) ^ p * ((N : ℝ)⁻¹) ^ p) by
      ring, h1, mul_one]
  have hYY0 : 0 ≤ (N : ℝ) ^ 2 * (Yc * Yd) := mul_nonneg (by positivity) (mul_nonneg hYc0 hYd0)
  have hmonoCL : CL ^ p ≤ (max 1 CL) ^ (p + 2) :=
    calc CL ^ p ≤ (max 1 CL) ^ p := pow_le_pow_left₀ hCL (le_max_right _ _) p
      _ ≤ (max 1 CL) ^ (p + 2) := pow_le_pow_right₀ hQ1 (by omega)
  have key : (N : ℝ) ^ (p + 2 + 1) * (A * (X ^ p * (Yc * Yd)))
      ≤ K0 * ((max 1 CL) ^ (p + 2) * (N : ℝ) ^ (e + ρ₁ + ρ₂)) := by
    have s2 : A * (X ^ p * (Yc * Yd)) ≤ A * ((CL * (N : ℝ)⁻¹) ^ p * (Yc * Yd)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hXp (mul_nonneg hYc0 hYd0)) hA
    have s3 : (N : ℝ) ^ (p + 2 + 1) * (A * (X ^ p * (Yc * Yd)))
        ≤ (N : ℝ) ^ (p + 2 + 1) * (A * ((CL * (N : ℝ)⁻¹) ^ p * (Yc * Yd))) :=
      mul_le_mul_of_nonneg_left s2 hNp3
    have s4 : (N : ℝ) ^ (p + 2 + 1) * (A * ((CL * (N : ℝ)⁻¹) ^ p * (Yc * Yd)))
        = (A * CL ^ p) * (N : ℝ) ^ 3 * (Yc * Yd) := by
      rw [mul_pow, ← hinv]
      ring
    have s6 : (A * N) * ((N : ℝ) ^ 2 * (Yc * Yd)) * CL ^ p
        ≤ (K0 * (N : ℝ) ^ e) * ((N : ℝ) ^ 2 * (Yc * Yd)) * CL ^ p :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAN hYY0) (pow_nonneg hCL p)
    have s7 : (K0 * (N : ℝ) ^ e) * ((N : ℝ) ^ 2 * (Yc * Yd)) * CL ^ p
        = K0 * (CL ^ p * (N : ℝ) ^ (e + ρ₁ + ρ₂)) := by
      rw [hYY2, hE]
      ring
    have s8 : K0 * (CL ^ p * (N : ℝ) ^ (e + ρ₁ + ρ₂))
        ≤ K0 * ((max 1 CL) ^ (p + 2) * (N : ℝ) ^ (e + ρ₁ + ρ₂)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmonoCL hEpos) hK0
    calc (N : ℝ) ^ (p + 2 + 1) * (A * (X ^ p * (Yc * Yd)))
        ≤ (N : ℝ) ^ (p + 2 + 1) * (A * ((CL * (N : ℝ)⁻¹) ^ p * (Yc * Yd))) := s3
      _ = (A * CL ^ p) * (N : ℝ) ^ 3 * (Yc * Yd) := s4
      _ = (A * N) * ((N : ℝ) ^ 2 * (Yc * Yd)) * CL ^ p := by ring
      _ ≤ (K0 * (N : ℝ) ^ e) * ((N : ℝ) ^ 2 * (Yc * Yd)) * CL ^ p := s6
      _ = K0 * (CL ^ p * (N : ℝ) ^ (e + ρ₁ + ρ₂)) := s7
      _ ≤ K0 * ((max 1 CL) ^ (p + 2) * (N : ℝ) ^ (e + ρ₁ + ρ₂)) := s8
  have hfinal : (N : ℝ) ^ (p + 2 + 1) * (Measure.pi (fun _ : Fin (p + 2 + 1) => μ) (ggpE S Rg Rc Rd (p + 2))).toReal
      ≤ (N : ℝ) ^ (p + 2 + 1) * (((p + 2 + 1 : ℕ) : ℝ) * (A * (X ^ p * (Yc * Yd)))) :=
    mul_le_mul_of_nonneg_left hmeas_real hNp3
  refine hfinal.trans ?_
  have hc1 : ((p + 2 + 1 : ℕ) : ℝ) = ((p + 2 : ℕ) : ℝ) + 1 := by push_cast; ring
  have hsplit : (N : ℝ) ^ (p + 2 + 1) * (((p + 2 + 1 : ℕ) : ℝ) * (A * (X ^ p * (Yc * Yd))))
      = ((p + 2 + 1 : ℕ) : ℝ) * ((N : ℝ) ^ (p + 2 + 1) * (A * (X ^ p * (Yc * Yd)))) := by ring
  rw [hsplit, hc1]
  exact mul_le_mul_of_nonneg_left key (by positivity)

end ChaosF.Proofs
