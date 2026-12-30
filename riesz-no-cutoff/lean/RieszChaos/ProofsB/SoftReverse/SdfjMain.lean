module

public import RieszChaos.ProofsB.SoftReverse.SdfjAlg

/-! # Integral bounds for `∫ Q_t P_u` and `∫ P_t H_u` (prefix `sdfj_`)

Each product is expanded into six resp. nine monomials; each monomial integral is bounded by the
cross and single fibre bounds of `SdfjX`, and every monomial is `≤ K₀ t S` with
`S = 1 + √d (1 + log(1/d))`. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open RieszChaos RieszChaos.ProofsB.SoftUniform

namespace RieszChaos.ProofsB

lemma sdfj_mono_term {I c x m S K₀ : ℝ} (hI : I ≤ c * x * m) (hc : 0 ≤ c) (hcK : c ≤ K₀)
    (hx : 0 ≤ x) (hm : 0 ≤ m) (hmS : m ≤ S) : I ≤ K₀ * x * S := by
  calc I ≤ c * x * m := hI
    _ ≤ c * x * S := mul_le_mul_of_nonneg_left hmS (mul_nonneg hc hx)
    _ ≤ K₀ * x * S := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcK hx) (hm.trans hmS)

lemma sdfj_int_add {μ : Measure Phase} [IsProbabilityMeasure μ] {f g : Phase × Phase → ℝ}
    (hf : sdfj_Bdd f) (hg : sdfj_Bdd g) :
    ∫ p, (f p + g p) ∂(μ.prod μ) = ∫ p, f p ∂(μ.prod μ) + ∫ p, g p ∂(μ.prod μ) :=
  integral_add (sdfj_integrable hf) (sdfj_integrable hg)

/-- Bounds for the six monomials of `Q_t P_u` and the nine monomials of `P_t H_u`. -/
lemma sdfj_QP_le {d t u K₀ Kc KA KB : ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hd : 0 < d) (hd1 : d ≤ 1) (ht : 0 ≤ t) (htu : t ≤ u) (hu1 : u ≤ 1)
    (hKc : 0 ≤ Kc) (hKA : 0 ≤ KA) (hKB : 0 ≤ KB)
    (hK₀c : Kc ≤ K₀) (hK₀A : KA ≤ K₀) (hK₀B : KB ≤ K₀) (hK₀1 : 1 ≤ K₀)
    (hμ : IsProbabilityMeasure (vlasovMeasure g 0))
    (hAt : sdfj_Bdd (sdfj_A d Φ t)) (hAu : sdfj_Bdd (sdfj_A d Φ u))
    (hBt : sdfj_Bdd (sdfj_B d Φ t)) (hBu : sdfj_Bdd (sdfj_B d Φ u))
    (x1 : ∫ p, sdfj_A d Φ t p * sdfj_A d Φ u p ∂((vlasovMeasure g 0).prod (vlasovMeasure g 0))
      ≤ Kc * t * (1 + Real.log (1 / d)))
    (x2 : ∫ p, sdfj_B d Φ t p * sdfj_A d Φ u p ∂((vlasovMeasure g 0).prod (vlasovMeasure g 0))
      ≤ Kc * t)
    (x3 : ∫ p, sdfj_A d Φ t p * sdfj_B d Φ u p ∂((vlasovMeasure g 0).prod (vlasovMeasure g 0))
      ≤ Kc * t)
    (x4 : ∫ p, sdfj_B d Φ t p * sdfj_B d Φ u p ∂((vlasovMeasure g 0).prod (vlasovMeasure g 0))
      ≤ Kc * t)
    (y1 : ∫ p, sdfj_A d Φ t p ∂((vlasovMeasure g 0).prod (vlasovMeasure g 0)) ≤ KA * t)
    (y2 : ∫ p, sdfj_A d Φ u p ∂((vlasovMeasure g 0).prod (vlasovMeasure g 0)) ≤ KA * u)
    (y3 : ∫ p, sdfj_B d Φ t p ∂((vlasovMeasure g 0).prod (vlasovMeasure g 0)) ≤ KB * t)
    (y4 : ∫ p, sdfj_B d Φ u p ∂((vlasovMeasure g 0).prod (vlasovMeasure g 0)) ≤ KB * u) :
    (∫ p, sdfj_Q d Φ t p * sdfj_P d Φ u p ∂((vlasovMeasure g 0).prod (vlasovMeasure g 0))
        ≤ 6 * K₀ * t * (1 + Real.sqrt d * (1 + Real.log (1 / d)))) ∧
    (∫ p, sdfj_P d Φ t p * sdfj_H d Φ u p ∂((vlasovMeasure g 0).prod (vlasovMeasure g 0))
        ≤ 9 * K₀ * t * (1 + Real.sqrt d * (1 + Real.log (1 / d)))) := by
  set ν := (vlasovMeasure g 0).prod (vlasovMeasure g 0) with hν
  have hsq0 : 0 ≤ Real.sqrt d := Real.sqrt_nonneg d
  have hsq1 : Real.sqrt d ≤ 1 := Real.sqrt_le_one.mpr hd1
  have hℓ : 0 ≤ Real.log (1 / d) := Real.log_nonneg (one_le_one_div hd hd1)
  set ℓ := Real.log (1 / d) with hℓdef
  set s := Real.sqrt d with hsdef
  set S := 1 + s * (1 + ℓ) with hS
  have hL : 0 ≤ s * (1 + ℓ) := mul_nonneg hsq0 (by linarith)
  have hSge1 : 1 ≤ S := by linarith
  have hS0 : 0 ≤ S := by linarith
  have hu0 : 0 ≤ u := ht.trans htu
  have hK₀0 : 0 ≤ K₀ := by linarith
  -- common facts on the multipliers
  have m_one : (1:ℝ) ≤ S := hSge1
  have m_s : s ≤ S := by nlinarith
  have m_sL : s * (1 + ℓ) ≤ S := by linarith
  have m_su : s * u ≤ S := by
    have : s * u ≤ 1 := by nlinarith
    linarith
  have m_u : u ≤ S := by linarith
  have m_0 : (0:ℝ) ≤ 1 := zero_le_one
  -- the six monomials of Q_t P_u
  have bf1 : sdfj_Bdd (fun p => sdfj_A d Φ t p * sdfj_B d Φ u p) := sdfj_Bdd_mul hAt hBu
  have bf2 : sdfj_Bdd (fun p => s * (sdfj_A d Φ t p * sdfj_A d Φ u p)) :=
    sdfj_Bdd_smul _ (sdfj_Bdd_mul hAt hAu)
  have bf3 : sdfj_Bdd (fun p => (s * u) * sdfj_A d Φ t p) := sdfj_Bdd_smul _ hAt
  have bf4 : sdfj_Bdd (fun p => t * sdfj_B d Φ u p) := sdfj_Bdd_smul _ hBu
  have bf5 : sdfj_Bdd (fun p => (s * t) * sdfj_A d Φ u p) := sdfj_Bdd_smul _ hAu
  have bf6 : sdfj_Bdd (fun _ : Phase × Phase => s * t * u) := sdfj_Bdd_const _
  have hQP : (fun p => sdfj_Q d Φ t p * sdfj_P d Φ u p) = fun p =>
      sdfj_A d Φ t p * sdfj_B d Φ u p + s * (sdfj_A d Φ t p * sdfj_A d Φ u p)
        + (s * u) * sdfj_A d Φ t p + t * sdfj_B d Φ u p + (s * t) * sdfj_A d Φ u p + s * t * u := by
    funext p
    simp only [sdfj_Q, sdfj_P, hsdef]
    ring
  have hQPi : ∫ p, sdfj_Q d Φ t p * sdfj_P d Φ u p ∂ν
      = ∫ p, sdfj_A d Φ t p * sdfj_B d Φ u p ∂ν + s * ∫ p, sdfj_A d Φ t p * sdfj_A d Φ u p ∂ν
        + (s * u) * ∫ p, sdfj_A d Φ t p ∂ν + t * ∫ p, sdfj_B d Φ u p ∂ν
        + (s * t) * ∫ p, sdfj_A d Φ u p ∂ν + s * t * u := by
    rw [hQP]
    rw [sdfj_int_add (sdfj_Bdd_add (sdfj_Bdd_add (sdfj_Bdd_add (sdfj_Bdd_add bf1 bf2) bf3) bf4) bf5) bf6]
    rw [sdfj_int_add (sdfj_Bdd_add (sdfj_Bdd_add (sdfj_Bdd_add bf1 bf2) bf3) bf4) bf5]
    rw [sdfj_int_add (sdfj_Bdd_add (sdfj_Bdd_add bf1 bf2) bf3) bf4]
    rw [sdfj_int_add (sdfj_Bdd_add bf1 bf2) bf3]
    rw [sdfj_int_add bf1 bf2]
    rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul]
    simp [hν]
  -- bounds of the six monomials of Q_t P_u
  have T1 : ∫ p, sdfj_A d Φ t p * sdfj_B d Φ u p ∂ν ≤ K₀ * t * S :=
    sdfj_mono_term (c := Kc) (m := 1) (by rw [mul_one]; exact x3) hKc hK₀c ht zero_le_one m_one
  have T2 : s * ∫ p, sdfj_A d Φ t p * sdfj_A d Φ u p ∂ν ≤ K₀ * t * S :=
    sdfj_mono_term (c := Kc) (m := s * (1 + ℓ)) (by
      calc s * ∫ p, sdfj_A d Φ t p * sdfj_A d Φ u p ∂ν ≤ s * (Kc * t * (1 + ℓ)) :=
            mul_le_mul_of_nonneg_left x1 hsq0
        _ = Kc * t * (s * (1 + ℓ)) := by ring) hKc hK₀c ht hL m_sL
  have T3 : (s * u) * ∫ p, sdfj_A d Φ t p ∂ν ≤ K₀ * t * S :=
    sdfj_mono_term (c := KA) (m := s * u) (by
      calc (s * u) * ∫ p, sdfj_A d Φ t p ∂ν ≤ (s * u) * (KA * t) :=
            mul_le_mul_of_nonneg_left y1 (mul_nonneg hsq0 hu0)
        _ = KA * t * (s * u) := by ring) hKA hK₀A ht (mul_nonneg hsq0 hu0) m_su
  have T4 : t * ∫ p, sdfj_B d Φ u p ∂ν ≤ K₀ * t * S :=
    sdfj_mono_term (c := KB) (m := u) (by
      calc t * ∫ p, sdfj_B d Φ u p ∂ν ≤ t * (KB * u) := mul_le_mul_of_nonneg_left y4 ht
        _ = KB * t * u := by ring) hKB hK₀B ht hu0 m_u
  have T5 : (s * t) * ∫ p, sdfj_A d Φ u p ∂ν ≤ K₀ * t * S :=
    sdfj_mono_term (c := KA) (m := s * u) (by
      calc (s * t) * ∫ p, sdfj_A d Φ u p ∂ν ≤ (s * t) * (KA * u) :=
            mul_le_mul_of_nonneg_left y2 (mul_nonneg hsq0 ht)
        _ = KA * t * (s * u) := by ring) hKA hK₀A ht (mul_nonneg hsq0 hu0) m_su
  have T6 : s * t * u ≤ K₀ * t * S :=
    sdfj_mono_term (c := 1) (m := s * u) (by linarith [show s * t * u = 1 * t * (s * u) by ring])
      zero_le_one (by linarith) ht (mul_nonneg hsq0 hu0) m_su
  have hA : ∫ p, sdfj_Q d Φ t p * sdfj_P d Φ u p ∂ν ≤ 6 * K₀ * t * S := by
    rw [hQPi]
    nlinarith [T1, T2, T3, T4, T5, T6]
  -- the nine monomials of P_t H_u
  have bg1 : sdfj_Bdd (fun p => sdfj_B d Φ t p * sdfj_B d Φ u p) := sdfj_Bdd_mul hBt hBu
  have bg2 : sdfj_Bdd (fun p => sdfj_B d Φ t p * sdfj_A d Φ u p) := sdfj_Bdd_mul hBt hAu
  have bg4 : sdfj_Bdd (fun p => s * (sdfj_A d Φ t p * sdfj_B d Φ u p)) :=
    sdfj_Bdd_smul _ (sdfj_Bdd_mul hAt hBu)
  have bg5 : sdfj_Bdd (fun p => s * (sdfj_A d Φ t p * sdfj_A d Φ u p)) :=
    sdfj_Bdd_smul _ (sdfj_Bdd_mul hAt hAu)
  have bg6 : sdfj_Bdd (fun p => s * sdfj_A d Φ t p) := sdfj_Bdd_smul _ hAt
  have bg7 : sdfj_Bdd (fun p => (s * t) * sdfj_B d Φ u p) := sdfj_Bdd_smul _ hBu
  have bg8 : sdfj_Bdd (fun p => (s * t) * sdfj_A d Φ u p) := sdfj_Bdd_smul _ hAu
  have bg9 : sdfj_Bdd (fun _ : Phase × Phase => s * t) := sdfj_Bdd_const _
  have hPH : (fun p => sdfj_P d Φ t p * sdfj_H d Φ u p) = fun p =>
      sdfj_B d Φ t p * sdfj_B d Φ u p + sdfj_B d Φ t p * sdfj_A d Φ u p + sdfj_B d Φ t p
        + s * (sdfj_A d Φ t p * sdfj_B d Φ u p) + s * (sdfj_A d Φ t p * sdfj_A d Φ u p)
        + s * sdfj_A d Φ t p + (s * t) * sdfj_B d Φ u p + (s * t) * sdfj_A d Φ u p + s * t := by
    funext p
    simp only [sdfj_P, sdfj_H, hsdef]
    ring
  have hPHi : ∫ p, sdfj_P d Φ t p * sdfj_H d Φ u p ∂ν
      = ∫ p, sdfj_B d Φ t p * sdfj_B d Φ u p ∂ν + ∫ p, sdfj_B d Φ t p * sdfj_A d Φ u p ∂ν
        + ∫ p, sdfj_B d Φ t p ∂ν + s * ∫ p, sdfj_A d Φ t p * sdfj_B d Φ u p ∂ν
        + s * ∫ p, sdfj_A d Φ t p * sdfj_A d Φ u p ∂ν + s * ∫ p, sdfj_A d Φ t p ∂ν
        + (s * t) * ∫ p, sdfj_B d Φ u p ∂ν + (s * t) * ∫ p, sdfj_A d Φ u p ∂ν + s * t := by
    rw [hPH]
    have s1 := sdfj_Bdd_add bg1 bg2
    have s2 := sdfj_Bdd_add s1 hBt
    have s3 := sdfj_Bdd_add s2 bg4
    have s4 := sdfj_Bdd_add s3 bg5
    have s5 := sdfj_Bdd_add s4 bg6
    have s6 := sdfj_Bdd_add s5 bg7
    have s7 := sdfj_Bdd_add s6 bg8
    rw [sdfj_int_add s7 bg9, sdfj_int_add s6 bg8, sdfj_int_add s5 bg7, sdfj_int_add s4 bg6,
      sdfj_int_add s3 bg5, sdfj_int_add s2 bg4, sdfj_int_add s1 hBt, sdfj_int_add bg1 bg2]
    rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul]
    simp [hν]
  have G1 : ∫ p, sdfj_B d Φ t p * sdfj_B d Φ u p ∂ν ≤ K₀ * t * S :=
    sdfj_mono_term (c := Kc) (m := 1) (by rw [mul_one]; exact x4) hKc hK₀c ht zero_le_one m_one
  have G2 : ∫ p, sdfj_B d Φ t p * sdfj_A d Φ u p ∂ν ≤ K₀ * t * S :=
    sdfj_mono_term (c := Kc) (m := 1) (by rw [mul_one]; exact x2) hKc hK₀c ht zero_le_one m_one
  have G3 : ∫ p, sdfj_B d Φ t p ∂ν ≤ K₀ * t * S :=
    sdfj_mono_term (c := KB) (m := 1) (by rw [mul_one]; exact y3) hKB hK₀B ht zero_le_one m_one
  have G4 : s * ∫ p, sdfj_A d Φ t p * sdfj_B d Φ u p ∂ν ≤ K₀ * t * S :=
    sdfj_mono_term (c := Kc) (m := s) (by
      calc s * ∫ p, sdfj_A d Φ t p * sdfj_B d Φ u p ∂ν ≤ s * (Kc * t) :=
            mul_le_mul_of_nonneg_left x3 hsq0
        _ = Kc * t * s := by ring) hKc hK₀c ht hsq0 m_s
  have G5 : s * ∫ p, sdfj_A d Φ t p * sdfj_A d Φ u p ∂ν ≤ K₀ * t * S :=
    sdfj_mono_term (c := Kc) (m := s * (1 + ℓ)) (by
      calc s * ∫ p, sdfj_A d Φ t p * sdfj_A d Φ u p ∂ν ≤ s * (Kc * t * (1 + ℓ)) :=
            mul_le_mul_of_nonneg_left x1 hsq0
        _ = Kc * t * (s * (1 + ℓ)) := by ring) hKc hK₀c ht hL m_sL
  have G6 : s * ∫ p, sdfj_A d Φ t p ∂ν ≤ K₀ * t * S :=
    sdfj_mono_term (c := KA) (m := s) (by
      calc s * ∫ p, sdfj_A d Φ t p ∂ν ≤ s * (KA * t) := mul_le_mul_of_nonneg_left y1 hsq0
        _ = KA * t * s := by ring) hKA hK₀A ht hsq0 m_s
  have G7 : (s * t) * ∫ p, sdfj_B d Φ u p ∂ν ≤ K₀ * t * S :=
    sdfj_mono_term (c := KB) (m := s * u) (by
      calc (s * t) * ∫ p, sdfj_B d Φ u p ∂ν ≤ (s * t) * (KB * u) :=
            mul_le_mul_of_nonneg_left y4 (mul_nonneg hsq0 ht)
        _ = KB * t * (s * u) := by ring) hKB hK₀B ht (mul_nonneg hsq0 hu0) m_su
  have G8 : (s * t) * ∫ p, sdfj_A d Φ u p ∂ν ≤ K₀ * t * S :=
    sdfj_mono_term (c := KA) (m := s * u) (by
      calc (s * t) * ∫ p, sdfj_A d Φ u p ∂ν ≤ (s * t) * (KA * u) :=
            mul_le_mul_of_nonneg_left y2 (mul_nonneg hsq0 ht)
        _ = KA * t * (s * u) := by ring) hKA hK₀A ht (mul_nonneg hsq0 hu0) m_su
  have G9 : s * t ≤ K₀ * t * S :=
    sdfj_mono_term (c := 1) (m := s) (by linarith [show s * t = 1 * t * s by ring])
      zero_le_one (by linarith) ht hsq0 m_s
  have hB' : ∫ p, sdfj_P d Φ t p * sdfj_H d Φ u p ∂ν ≤ 9 * K₀ * t * S := by
    rw [hPHi]
    nlinarith [G1, G2, G3, G4, G5, G6, G7, G8, G9]
  exact ⟨hA, hB'⟩

end RieszChaos.ProofsB
