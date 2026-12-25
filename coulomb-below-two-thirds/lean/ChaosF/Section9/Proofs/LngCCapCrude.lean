module

public import ChaosF.Section9.Proofs.LngCCapDefs
public import ChaosF.Section9.Proofs.LngBInhData
public import ChaosF.Section3.Proofs.RfFinal
public import ChaosF.Section3.Proofs.RfQC

/-! Crude capacity bound for the boundary slabs. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block sc eW)
open Set MeasureTheory

lemma lngC_cap_crude {N : ℕ} {ζ : ℝ → ℝ} {C₀ t Vb : ℝ} (D : Block N)
    (A : Finset (Fin N)) (E : Fin N → ℝ) (B : rf_Box)
    (hD : Work.Data ζ (lngB_inh_par D) (1 / 100000) C₀ 3 A E D.γ t)
    (hOK : rf_BoxOK N (lngC_cap_par D 0) t (100 * logScale N) Vb B)
    (hα : 0 ≤ B.α) (hβ : B.β ≤ t) :
    let P := lngC_cap_par D 0
    (∑ i ∈ A, ((∫ u in B.α..B.β, P.lam * rf_L P.ε A D.γ i u * rf_f P B D.γ i u) +
      ∑ τ ∈ B.E, P.lam * rf_L P.ε A D.γ i τ)) ≤
      (P.lam * D.k) * (∑ i ∈ A, ((∫ u in B.α..B.β, rf_f P B D.γ i u) + B.E.card)) := by
  intro P
  have hε : 0 < P.ε := hD.pos.2.1
  have hlam : 0 ≤ P.lam := by
    change 0 ≤ charge N / D.ε / sc eW N ^ 2
    have hq : 0 ≤ charge N := by unfold charge; positivity
    exact div_nonneg (div_nonneg hq hε.le) (sq_nonneg _)
  have hrow (i : Fin N) (u : ℝ) : P.lam * rf_L P.ε A D.γ i u ≤ P.lam * D.k :=
    mul_le_mul_of_nonneg_left ((rf_L_le_card hε A D.γ i u).trans hD.card) hlam
  have hx (i : Fin N) : ContinuousOn (fun u => (D.γ u i).1) (Icc 0 t) :=
    fun u hu => (hD.system.position i (Finset.mem_univ i) u hu).continuousWithinAt
  have hv (i : Fin N) : ContinuousOn (fun u => (D.γ u i).2) (Icc 0 t) :=
    fun u hu => (hD.system.velocity i (Finset.mem_univ i) u hu).continuousWithinAt
  have hsub : Icc B.α B.β ⊆ Icc (0 : ℝ) t := Icc_subset_Icc hα hβ
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hf : IntervalIntegrable (rf_f P B D.γ i) volume B.α B.β := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hOK.le]
    exact (rf_f_int P hε B D.γ i (hx i) (hv i)
      (fun m hm e he => (hOK.cont m hm e he).1)).mono_set hsub
  have hcont : ContinuousOn (fun u => P.lam * rf_L P.ε A D.γ i u) (uIcc B.α B.β) := by
    rw [uIcc_of_le hOK.le]
    exact (continuousOn_const.mul (rf_L_contOn hε A D.γ hx i)).mono hsub
  have hI : (∫ u in B.α..B.β, P.lam * rf_L P.ε A D.γ i u * rf_f P B D.γ i u) ≤
      (P.lam * D.k) * (∫ u in B.α..B.β, rf_f P B D.γ i u) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hOK.le (hf.continuousOn_mul hcont) (hf.const_mul _)
      (fun u _ => mul_le_mul_of_nonneg_right (hrow i u)
        (rf_f_nonneg P hε B hOK.U_pos.le hOK.a_pos.le D.γ i u))
  have hE : (∑ τ ∈ B.E, P.lam * rf_L P.ε A D.γ i τ) ≤ (P.lam * D.k) * (B.E.card : ℝ) := by
    simpa only [nsmul_eq_mul, mul_comm (B.E.card : ℝ)] using
      (Finset.sum_le_card_nsmul B.E _ (P.lam * D.k) fun τ _ => hrow i τ)
  simpa only [mul_add] using add_le_add hI hE

end ChaosF.Proofs
