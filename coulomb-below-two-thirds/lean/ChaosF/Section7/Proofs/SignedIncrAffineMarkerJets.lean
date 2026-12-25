module
public import ChaosF.Section7.Proofs.SignedIncrMarkerProduct
public import ChaosF.Section7.Proofs.SignedIncrMarkerProfile

@[expose] public section
namespace ChaosF.S7
open Set Metric MeasureTheory S6 ChaosF.Proofs

/-- For each active marker factor, probing one endpoint gives a
translated or reflected convolution; if neither endpoint is probed
the factor is constant. -/
theorem signed_incr_affine_marker_jets {F : Pred} {N : ℕ}
    (s : ℝ) (Zh : Config N) (ξ : Fin N → Pos) (e i k : Fin N) (hik : i≠k)
    (Em : ℝ → ℝ) (hEm : ∀ t, Em t ∈ Icc (0:ℝ) 1) (hα : F.α ≤ F.θ) (hP : F.P.Ok)
    (C : ℝ) (hC₀ : 0 ≤ C)
    (hC : ∀ x, ∀ j ≤ (2:ℕ), ‖iteratedFDeriv ℝ j (fun z => F.P.ψm (-z)) x‖ ≤ C) :
    let M := fun x => signedIncrAffineMarker (F:=F) s Zh (Function.update ξ e x) Em i k
    let S := ball (0:Pos) 3
    ContDiffOn ℝ 2 M S ∧ ∀ x ∈ S, ∀ j : ℕ, 1 ≤ j → j ≤ 2 →
      ‖iteratedFDeriv ℝ j M x‖  ≤  C*volume.real (closedBall (0:Pos) 4) := by
  let S := ball (0:Pos) 3
  let R := scRf N
  let Y := fun t => (F.rel s Zh i k t).1
  have hCψ (x : Pos) (hx : 1<‖x‖) : F.P.ψm x=0 :=
    hP.ψm.support _ (by linarith)
  have hψ : ContDiff ℝ 2 F.P.ψm := hP.ψm.smooth.of_le (by norm_num)
  have H (Y₀ : ℝ → Pos) := signed_incr_marker_profile Em Y₀ R F.P.ωm F.P.ψm F.α F.θ
    hα hP.ωm.1.continuous hP.ωm.2.1 hEm hψ hCψ C hC
  by_cases hi : i=e
  · subst e
    let Y₀ := fun t => Y t+R • ξ k
    let m := fun x => PartF.Level1.markerW Em (fun t => Y₀ t+R • x) R F.P.ωm F.P.ψm F.α F.θ
    let neg := LinearIsometryEquiv.neg ℝ (E:=Pos)
    have he : (fun x => signedIncrAffineMarker (F:=F) s Zh (Function.update ξ i x) Em i k) =
        m ∘ neg := by
      funext x
      unfold m signedIncrAffineMarker
      simp only [Function.update_self,Function.update_of_ne hik.symm,Function.comp_apply,neg]
      congr 1
      funext t
      unfold Y₀ Y R
      change _ = (F.rel s Zh i k t).1 + scRf N • ξ k + scRf N • (-x)
      rw [smul_sub,smul_neg]
      abel
    have hN : MapsTo neg S S := by
      intro x hx
      simpa [S,neg,mem_ball,dist_zero_right] using hx
    have hpre : neg ⁻¹' S = S := by
      ext x
      change neg x ∈ S ↔ x ∈ S
      simp [neg,S,mem_ball,dist_zero_right]
    have hn (x : Pos) (hx : x ∈ S) (j : ℕ) :
        ‖iteratedFDeriv ℝ j (m ∘ neg) x‖=‖iteratedFDeriv ℝ j m (neg x)‖ := by
      have hh := neg.norm_iteratedFDerivWithin_comp_right m
        (isOpen_ball.uniqueDiffOn : UniqueDiffOn ℝ S) (hN hx) j
      rw [hpre,iteratedFDerivWithin_of_isOpen _ isOpen_ball hx,
        iteratedFDerivWithin_of_isOpen _ isOpen_ball (hN hx)] at hh
      exact hh
    dsimp only
    rw [he]
    refine ⟨(H Y₀).1.comp neg.toContinuousLinearEquiv.contDiff.contDiffOn hN,?_⟩
    intro x hx j hj hj₂
    rw [hn x hx j]
    exact (H Y₀).2 _ (hN hx) j hj₂
  · by_cases hk : k=e
    · subst e
      let Y₀ := fun t => Y t-R • ξ i
      have he : (fun x => signedIncrAffineMarker (F:=F) s Zh (Function.update ξ k x) Em i k) =
          fun x => PartF.Level1.markerW Em (fun t => Y₀ t+R • x) R F.P.ωm F.P.ψm F.α F.θ := by
        funext x
        unfold signedIncrAffineMarker
        simp only [Function.update_self,Function.update_of_ne hik]
        congr 1
        funext t
        unfold Y₀ Y R
        rw [smul_sub]
        abel
      dsimp only
      rw [he]
      exact ⟨(H Y₀).1,fun x hx j _ hj => (H Y₀).2 x hx j hj⟩
    · have he : (fun x => signedIncrAffineMarker (F:=F) s Zh (Function.update ξ e x) Em i k) =
          fun _ : Pos => signedIncrAffineMarker (F:=F) s Zh ξ Em i k := by
        funext x
        simp [signedIncrAffineMarker,Function.update_of_ne hi,Function.update_of_ne hk]
      dsimp only
      rw [he]
      refine ⟨contDiffOn_const,?_⟩
      intro x _ j hj _
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
      rw [iteratedFDeriv_succ_const]
      simp only [Pi.zero_apply,norm_zero]
      exact mul_nonneg hC₀ ENNReal.toReal_nonneg

end ChaosF.S7
