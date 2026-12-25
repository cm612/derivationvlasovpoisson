module

public import RieszChaos.ProofsB.Mid.MidScalarSecondChord
public import RieszChaos.ProofsB.Mid.MidN7K

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory
open scoped Interval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/-- Actual k-projection of the normalized scalar Z kernel. Q need only
majorize the weighted Hessian chord and have a row second moment, not
be pointwise of its row size. The cancellation removes the linear term. -/
theorem mid_Z_k_of_chord {μ : Measure Phase} [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 0<N) {L : ℝ} (hL : 0<L)
    (p : Phase→Phase→ℝ) (A : Phase→Phase→Pos) (i : Phase)
    (Q : Phase→Phase→ℝ)
    (hpm : Measurable (Function.uncurry p))
    (hAm : Measurable (Function.uncurry A))
    (hpd : ∀ j,ContDiff ℝ 2 (fun w=>p (i.1,w) j))
    (hD : Measurable (fun j=>fderiv ℝ (fun w=>p (i.1,w) j) i.2))
    (hQm : Measurable (Function.uncurry Q))
    {B C C₂ M : ℝ} (hB : 0≤B) (hC : 0≤C) (hC₂ : 0≤C₂) (hM : 0≤M)
    (hAb : ∀ k,‖A i k‖≤B) (hAc : ∫ k,A i k ∂μ=0)
    (hAr : ∫ k,‖A i k‖^2 ∂μ≤C₂^2)
    (hQ0 : ∀ k j,0≤Q k j) (hQb : ∀ k j,Q k j≤C)
    (hQr : ∀ k,∫ j,Q k j^2 ∂μ≤M^2)
    (hQ : ∀ k j,let t := (N:ℝ)⁻¹•A i k
      |∫ l in (0:ℝ)..1,(1-l) • fderiv ℝ (fun w=>fderiv ℝ (fun u=>p (i.1,u) j) w t) (i.2+l•t) t|
        ≤ ((N:ℝ)⁻¹)^2*‖A i k‖^2*Q k j) :
    ∫ j,(∫ k,midZKernel N L p A i j k ∂μ)^2 ∂μ ≤ (C₂^2*M/((N:ℝ)*L))^2 := by
  let t (k : Phase) := (N:ℝ)⁻¹•A i k
  let D (j : Phase) := fderiv ℝ (fun w=>p (i.1,w) j) i.2
  let V (k j : Phase) := p (i.1,i.2+t k) j-p i j
  let R (k j : Phase) := V k j-(N:ℝ)⁻¹*D j (A i k)
  have ha : Measurable (fun k=>A i k) := hAm.comp (measurable_const.prodMk measurable_id)
  have ht : Measurable t := (measurable_const : Measurable (fun _ : Phase=>(N:ℝ)⁻¹)).smul ha
  have hV : Measurable (Function.uncurry V) :=
    (hpm.comp ((measurable_const.prodMk (measurable_const.add (ht.comp measurable_fst))).prodMk measurable_snd)).sub
      (hpm.comp (measurable_const.prodMk measurable_snd))
  have hR : Measurable (Function.uncurry R) :=
    hV.sub ((((continuous_fst.clm_apply continuous_snd : Continuous (fun q : (Pos →L[ℝ] ℝ) × Pos => q.1 q.2)).measurable).comp ((hD.comp measurable_snd).prodMk (ha.comp measurable_fst))).const_mul _)
  have hchord (k j : Phase) : |R k j| ≤ ((N:ℝ)⁻¹)^2*‖A i k‖^2*Q k j := by
    have H := mid_scalar_second_chord (fun w=>p (i.1,w) j) (hpd j) i.2 (t k)
    have HH := hQ k j
    dsimp only at HH
    rw [←H] at HH
    simpa [R,V,D,t, map_smul,smul_eq_mul] using HH
  have he (k j : Phase) : V k j = (((N:ℝ)⁻¹) • D j) (A i k)+R k j := by
    simp [R,smul_eq_mul]
  have H := mid_N7_k (μ:=μ) (ν:=μ) (fun k=>A i k) (fun j=>((N:ℝ)⁻¹) • D j) V R Q
    ha hR hQm hN hB hC hC₂ hM hAb hAc hAr hQ0 hQb hQr hchord he
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  simp_rw [midZKernel,←show ∀ j k, V k j = p (i.1,i.2+(N:ℝ)⁻¹•A i k) j-p i j from fun _ _=>rfl,
    integral_const_mul,mul_pow]
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left H (sq_nonneg _)).trans_eq ?_
  field_simp

end RieszChaos.ProofsB
