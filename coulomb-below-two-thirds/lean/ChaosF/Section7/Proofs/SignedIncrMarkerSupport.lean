module
public import ChaosF.Section7.Proofs.SignedIncrMarkerPathError
public import ChaosF.Section6.Proofs.RestoreProfiles

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs

/-- A marker is identically zero on a path that never visits the
enlarged bump support. -/
theorem signed_incr_far_marker_zero (P : Prof) (hP : P.Ok)
    (Em : ℝ → ℝ) (Y : ℝ → Pos) (R a b : ℝ) (hR : 0<R) (hab : a ≤ b)
    (hfar : ∀ t ∈ Icc a b, 4*R ≤ ‖Y t‖) :
    PartF.Level1.markerW Em Y R P.ωm P.ψm a b=0 := by
  letI : Nonempty (Icc a b) := ⟨⟨a,le_rfl,hab⟩⟩
  unfold PartF.Level1.markerW
  have hz (z : Pos) : (P.ψm z*⨆ t : Icc a b,Em t*P.ωm (R⁻¹*‖Y t+R • z‖)) = 0 := by
    by_cases hz : (1:ℝ)/10<‖z‖
    · rw [hP.ψm.support z hz,zero_mul]
    · have hcut (t : Icc a b) : P.ωm (R⁻¹*‖Y t+R • z‖)=0 := by
        have htri := norm_sub_le (Y t+R • z) (R • z)
        rw [add_sub_cancel_right,norm_smul,Real.norm_of_nonneg hR.le] at htri
        have hbump : R*‖z‖ ≤ R/10 :=
          (mul_le_mul_of_nonneg_left (le_of_not_gt hz) hR.le).trans_eq (by ring)
        apply hP.ωm.2.2.2
        rw [inv_mul_eq_div]
        change (3.8:ℝ) ≤ ‖Y t+R • z‖/R
        rw [le_div_iff₀ hR]
        linarith [hfar t t.2]
      simp [hcut]
  simp [hz]

/-- Coarse nonadjacency forces every offset-shifted actual marker
and every translated coarse approximation with the same radius
budget to vanish. -/
theorem signed_incr_marker_nonadj {F : Pred} {N : ℕ} (s : ℝ) (Zh : Config N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hP : F.P.Ok) (R A : ℝ) (hR : R=scRf N) (hr : 0<R) (hA : 8 ≤ A)
    (i k : Fin N) (hik : i≠k) (hna : ¬(F.cgraph s Zh A).Adj i k)
    (Em : ℝ → ℝ) (Y : ℝ → Pos)
    (hclose : ∀ t ∈ Icc F.α F.θ, ‖Y t-(F.rel s Zh i k t).1‖ ≤ 4*R) :
    PartF.Level1.markerW Em Y R F.P.ωm F.P.ψm F.α F.θ=0 := by
  apply signed_incr_far_marker_zero F.P hP Em Y R F.α F.θ hr h.ok.order
  intro t ht
  have hfar : A*R<‖(F.rel s Zh i k t).1‖ := by
    by_contra! hc
    apply hna
    exact ⟨hik,Or.inl ⟨t,ht,by simpa [hR] using hc⟩⟩
  have htri := norm_sub_le (Y t) (Y t-(F.rel s Zh i k t).1)
  rw [sub_sub_cancel] at htri
  linarith [hclose t ht,mul_le_mul_of_nonneg_right hA hr.le]

end ChaosF.S7
