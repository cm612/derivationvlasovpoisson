module
public import ChaosF.Section7.Proofs.SignedGroupedFlags
public import ChaosF.Section7.Proofs.SignedHuberConvex
public import ChaosF.Section7.Proofs.SignedColourPlacementFibre

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory
open scoped ENNReal

theorem signed_huber_dilate (p k r : ℝ) (hp : 0 ≤ p) (hk : 1 ≤ k) (hr : 0 ≤ r) :
    signedHuber p (k*r) ≤ k^2*signedHuber p r := by
  by_cases h : r≤p
  · have he : signedHuber p r=r^2 := by simp [signedHuber,h]
    rw [he]
    exact (signed_huber_bounds p (k*r) hp (by positivity)).2.trans_eq (by ring)
  · have h' : p<r := lt_of_not_ge h
    have hkr : p < k*r := h'.trans_le (by nlinarith [mul_nonneg hr (sub_nonneg.mpr hk)])
    unfold signedHuber
    rw [if_neg h,if_neg hkr.not_ge]
    have hd : 0 ≤ 2*k*r-(k+1)*p := by
      nlinarith [mul_nonneg (show 0≤k by linarith) (sub_nonneg.mpr h'.le),
        mul_nonneg hp (sub_nonneg.mpr hk)]
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hk) hp) hd]

/-- Jensen's factor two is paid in the deterministic tolerance, so the
conditional event can use unscaled independent sources throughout. -/
theorem signed_grouped_unscaled {N m : ℕ}
    (w : (Fin (m+1) → Fin N) → ℝ) (hw : ∀ t, 0 ≤ w t)
    (X : Fin N → Fin N → Phase) (Φ Ψ : Phase → ℝ)
    (hΦ : ConvexOn ℝ univ Φ) (hcΦ : Continuous Φ) (hΨ : ∀ x, 0≤Ψ x)
    (a K : ℝ) (hK : 0≤K) (hscale : ∀ x, Φ ((2*a) • x)≤K*Ψ x) :
    open Classical in
    let T := fun t : Fin (m+1) → Fin N => Finset.univ.image t
    let E := Finset.univ.filter (fun t : Fin (m+1) → Fin N => Function.Injective t)
    let π := fun c i => signedColourPlacement c (fun t _ => w t) (fun _ => (0:Phase)) i
    let Y := fun (c : Fin N → Bool) i => ∑ j, if c j=false then X i j else 0
    ENNReal.ofReal (∑ t∈E, w t*Φ (a • (∑ j∈Finset.univ \ T t, X (t 0) j))) ≤
      ENNReal.ofReal ((2:ℝ)^(m+1)*K) *
        (∫⁻ c, ENNReal.ofReal (∑ i, π c i*Ψ (Y c i)) ∂signedColourLaw (Fin N)) := by
  classical
  let T := fun t : Fin (m+1) → Fin N => Finset.univ.image t
  let E := Finset.univ.filter (fun t : Fin (m+1) → Fin N => Function.Injective t)
  let π := fun c i => signedColourPlacement c (fun t _ => w t) (fun _ => (0:Phase)) i
  let Y := fun (c : Fin N → Bool) i => ∑ j, if c j=false then X i j else 0
  let ρ := signedColourLaw (Fin N)
  haveI : IsProbabilityMeasure ρ := by unfold ρ signedColourLaw; infer_instance
  have hπ (c i) : 0≤π c i := by
    apply Finset.sum_nonneg
    intro t _
    split_ifs <;> simp [hw]
  have h := signed_grouped_colour w hw (fun i j => a • X i j) Φ hΦ hcΦ
  dsimp only at h
  have hsum (t) : (∑ j∈Finset.univ \ T t, a • X (t 0) j) =
      a • (∑ j∈Finset.univ \ T t, X (t 0) j) := (Finset.smul_sum ..).symm
  have hY (c : Fin N → Bool) (i : Fin N) :
      (∑ j, if c j=false then (2:ℝ) • a • X i j else 0) = (2*a) • Y c i := by
    unfold Y
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp [mul_smul]
  change (∑ t∈E, w t*Φ (∑ j∈Finset.univ \ T t, a • X (t 0) j)) ≤
    (2:ℝ)^(m+1)*(∫ c, ∑ i, π c i*Φ (∑ j, if c j=false then (2:ℝ) • a • X i j else 0) ∂ρ) at h
  simp_rw [hsum,hY] at h
  have hM (c : Fin N → Bool) :
      (∑ i, π c i*Φ ((2*a) • Y c i)) ≤ K*(∑ i, π c i*Ψ (Y c i)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    exact (mul_le_mul_of_nonneg_left (hscale (Y c i)) (hπ c i)).trans_eq (by ring)
  have hI := integral_mono (Integrable.of_finite (μ:=ρ)) (Integrable.of_finite (μ:=ρ)) hM
  rw [integral_const_mul] at hI
  have hJ : (∫ c, ∑ i, π c i*Ψ (Y c i) ∂ρ) ≥ 0 :=
    integral_nonneg (fun c => Finset.sum_nonneg (fun i _ => mul_nonneg (hπ c i) (hΨ _)))
  change ENNReal.ofReal _ ≤ ENNReal.ofReal ((2:ℝ)^(m+1)*K) *
    (∫⁻ c, ENNReal.ofReal (∑ i, π c i*Ψ (Y c i)) ∂ρ)
  rw [←ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
      (ae_of_all _ (fun c => Finset.sum_nonneg (fun i _ => mul_nonneg (hπ c i) (hΨ _)))),
    ←ENNReal.ofReal_mul (by positivity : 0≤(2:ℝ)^(m+1)*K)]
  apply ENNReal.ofReal_le_ofReal
  exact h.trans ((mul_le_mul_of_nonneg_left hI (by positivity : (0:ℝ)≤2^(m+1))).trans_eq (by ring))

end ChaosF.S7
