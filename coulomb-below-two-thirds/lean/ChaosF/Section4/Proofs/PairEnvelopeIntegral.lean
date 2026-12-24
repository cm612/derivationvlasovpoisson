module
public import ChaosF.Section4.Proofs.PairInnerScales
public import ChaosF.Section4.Proofs.PairProjectionIntegral

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory

/-- Combine the two occupation estimates. A slow pair never enters
the core in this application; a fast pair has the projection majorant. -/
theorem pair_envelope_integral {a b : ℝ} (hab : a≤b) (ε r u : ℝ) (hε : 0<ε) (hr : 0<r) (hu : 0<u)
    (X V : ℝ→Pos) (v : Pos)
    (hX : ∀ t∈Icc a b,HasDerivAt X (V t) t) (hVc : ContinuousOn V (Icc a b))
    (hclose : ∀ t∈Icc a b,‖V t-v‖≤u/4)
    (hmin : ∀ t∈Icc a b,r≤max ε ‖X t‖)
    (hfast : r≤2*ε → u=‖v‖) :
    ∃ G : ℝ→ℝ,IntervalIntegrable G volume a b ∧
      (∀ t∈Icc a b,0≤G t) ∧ (∫ t in a..b,G t)≤24/(r*u) ∧
      ∀ᵐ t ∂volume.restrict (Ioc a b), X t≠0 ∧
        (‖X t‖≤2*ε → ε⁻¹^2*Real.sqrt (ε/‖X t‖)≤G t) := by
  by_cases hs : r≤2*ε
  · have he := hfast hs
    obtain ⟨G,hG,hGn,hGi,hGa⟩ := pair_projection_majorant hab ε hε v (he ▸ hu) hX hVc
      (fun t ht=>by rw [←he]; exact hclose t ht)
    refine ⟨fun t=>ε⁻¹^2*G t,hG.const_mul _,fun t ht=>mul_nonneg (sq_nonneg _) (hGn t ht),?_,?_⟩
    · rw [intervalIntegral.integral_const_mul]
      refine (mul_le_mul_of_nonneg_left hGi (sq_nonneg _)).trans ?_
      rw [←he]
      calc
        _ = 12/(ε*u) := by field_simp <;> ring
        _ ≤ 24/(r*u) := by
          apply (div_le_div_iff₀ (mul_pos hε hu) (mul_pos hr hu)).2
          nlinarith only [mul_le_mul_of_nonneg_right hs hu.le]
    · filter_upwards [hGa] with t ht
      exact ⟨ht.1,fun h=>mul_le_mul_of_nonneg_left (ht.2 h) (sq_nonneg _)⟩
  · refine ⟨fun _=>0,intervalIntegrable_const,fun _ _=>le_rfl,by simp; positivity,?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have h := hmin t (Ioc_subset_Icc_self ht)
    have hx : 2*ε<‖X t‖ := by
      by_contra! hx
      exact hs (h.trans (max_le (by linarith) hx))
    exact ⟨norm_pos_iff.mp (by linarith),fun he=>False.elim ((not_le_of_gt hx) he)⟩

end ChaosF.Proofs
