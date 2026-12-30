module

public import RieszChaos.ProofsB.SoftReverse.SdeDefs

/-! # Time derivative of the Vlasov coordinates `ξ_s` (prefix `sde_`, item (1))

`d/ds sdeξ s Z i = N⁻¹ ∑_{k≠i} sdeK s (ξ_i) (ξ_k) - N⁻¹ sdeE s (ξ_i)`, proved at interior times
`s ∈ (0,T)`; the inverse-flow identities of the frame are used together with the chain rule. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.ProofsB.SoftUniform

/-- A product neighbourhood of an interior time. -/
lemma sde_mem_nhds_Ioo {T s : ℝ} (hs : s ∈ Ioo 0 T) (z : Phase) :
    (softTimeInterval T ×ˢ (univ : Set Phase)) ∈ 𝓝 (s, z) :=
  prod_mem_nhds (Icc_mem_nhds hs.1 hs.2) univ_mem

/-- Item (1), the derivative of the Vlasov coordinates of the particle `i` at interior times.
The normalisation: `regularisedAcceleration` carries the factor `N⁻¹`. -/
theorem sde_xi_deriv {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {N : ℕ} {S : ℝ → Config N → Config N}
    (hD : SdyData C d T χ g Φ) (hS : IsRegularisedParticleFlow χ d S) (Z : Config N)
    {s : ℝ} (hs : s ∈ Ioo 0 T) (i : Fin N) :
    HasDerivAt (fun r => sdeξ Φ S r Z i)
      ((N : ℝ)⁻¹ • ∑ k ∈ Finset.univ.erase i, sdeK χ d g Φ s (sdeξ Φ S s Z i) (sdeξ Φ S s Z k)
        - (N : ℝ)⁻¹ • sdeE χ d g Φ s (sdeξ Φ S s Z i)) s := by
  have hsI : s ∈ softTimeInterval T := Ioo_subset_Icc_self hs
  have h0 : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, hD.T_pos.le⟩
  have hF := hD.frame
  -- inverse-flow identities
  have hR : ∀ y : Phase, Φ s 0 (Φ 0 s y) = y := fun y => hF.sun_inverse_right h0 hsI y
  -- smoothness of the two-time maps near `(s, ·)`
  have hG : HasFDerivAt (fun p : ℝ × Phase => Φ 0 p.1 p.2)
      (fderiv ℝ (fun p : ℝ × Phase => Φ 0 p.1 p.2) (s, S s Z i)) (s, S s Z i) :=
    ((hF.contDiffOn_backward.contDiffAt (sde_mem_nhds_Ioo hs (S s Z i))).differentiableAt
      (by simp)).hasFDerivAt
  set xs : Phase := S s Z i with hxs
  set DG := fderiv ℝ (fun p : ℝ × Phase => Φ 0 p.1 p.2) (s, xs) with hDG
  set ξs : Phase := Φ 0 s xs with hξs
  have hP : HasFDerivAt (fun p : ℝ × Phase => Φ p.1 0 p.2)
      (fderiv ℝ (fun p : ℝ × Phase => Φ p.1 0 p.2) (s, ξs)) (s, ξs) :=
    ((hF.contDiffOn.contDiffAt (sde_mem_nhds_Ioo hs ξs)).differentiableAt (by simp)).hasFDerivAt
  set DP := fderiv ℝ (fun p : ℝ × Phase => Φ p.1 0 p.2) (s, ξs) with hDP
  -- partial derivatives in the phase variable
  set Ms : Phase →L[ℝ] Phase := DG.comp (ContinuousLinearMap.inr ℝ ℝ Phase) with hMs_def
  set Lh : Phase →L[ℝ] Phase := DP.comp (ContinuousLinearMap.inr ℝ ℝ Phase) with hLh_def
  have hMs : HasFDerivAt (fun y => Φ 0 s y) Ms xs := by
    have h := HasFDerivAt.comp xs hG (hasFDerivAt_prodMk_right s xs)
    exact h
  have hLs : HasFDerivAt (fun y => Φ s 0 y) Lh ξs := by
    have h := HasFDerivAt.comp ξs hP (hasFDerivAt_prodMk_right s ξs)
    exact h
  have hPξ : Φ s 0 ξs = xs := hR xs
  -- `Ms` inverts `Lh`
  have hMLid : Ms.comp Lh = ContinuousLinearMap.id ℝ Phase := by
    have hMs' : HasFDerivAt (fun y => Φ 0 s y) Ms (Φ s 0 ξs) := by rw [hPξ]; exact hMs
    have hc := HasFDerivAt.comp ξs hMs' hLs
    have heq : ((fun y => Φ 0 s y) ∘ (fun y => Φ s 0 y)) = fun y : Phase => y := by
      funext y
      exact hF.sun_inverse_left h0 hsI y
    rw [heq] at hc
    exact hc.unique (hasFDerivAt_id ξs)
  -- time derivative of `r ↦ Φ r 0 ξs`
  have hPt : HasDerivAt (fun r => Φ r 0 ξs)
      (kernelVlasovField (regularisedKernel 2 χ d) g s (Φ s 0 ξs)) s :=
    (hF.deriv s hsI 0 h0 ξs).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have hline : HasDerivAt (fun r : ℝ => (r, ξs)) ((1 : ℝ), (0 : Phase)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s ξs)
  have hDP1 : DP (1, 0) = kernelVlasovField (regularisedKernel 2 χ d) g s (Φ s 0 ξs) :=
    (HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => (r, ξs)) s hP hline).unique hPt
  -- the `r`-derivative `A` of `r ↦ Φ 0 r xs`
  set A : Phase := DG (1, 0) with hA_def
  have hGr : HasDerivAt (fun r : ℝ => Φ 0 r xs) A s :=
    HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => (r, xs)) s hG ((hasDerivAt_id s).prodMk (hasDerivAt_const s xs))
  have hcurve : HasDerivAt (fun r : ℝ => (r, Φ 0 r xs)) ((1 : ℝ), A) s :=
    (hasDerivAt_id s).prodMk hGr
  have hcomp2 : HasDerivAt (fun r => Φ r 0 (Φ 0 r xs)) (DP ((1 : ℝ), A)) s :=
    HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => (r, Φ 0 r xs)) s hP hcurve
  have hconst : (fun r => Φ r 0 (Φ 0 r xs)) =ᶠ[𝓝 s] fun _ => xs := by
    filter_upwards [Icc_mem_nhds hs.1 hs.2] with r hr
    exact hF.sun_inverse_right h0 hr xs
  have hconst' : HasDerivAt (fun r => Φ r 0 (Φ 0 r xs)) 0 s :=
    (hasDerivAt_const s xs).congr_of_eventuallyEq hconst
  have hDPA : DP ((1 : ℝ), A) = 0 := hcomp2.unique hconst'
  have hsplit : DP ((1 : ℝ), A) = DP ((1 : ℝ), (0 : Phase)) + Lh A := by
    show DP ((1 : ℝ), A) = DP ((1 : ℝ), (0 : Phase)) + DP ((0 : ℝ), A)
    rw [← map_add]
    congr 1
    ext <;> simp
  -- hence `Lh A = -V`
  set V : Phase := kernelVlasovField (regularisedKernel 2 χ d) g s (Φ s 0 ξs) with hV_def
  have hLA : Lh A = -V := by
    have h1 : DP ((1 : ℝ), (0 : Phase)) + Lh A = 0 := by rw [← hsplit, hDPA]
    rw [hDP1] at h1
    exact eq_neg_of_add_eq_zero_right h1
  have hAMs : A = -Ms V := by
    have h1 : Ms (Lh A) = A := by
      have := congrArg (fun L : Phase →L[ℝ] Phase => L A) hMLid
      simpa using this
    rw [← h1, hLA, map_neg]
  -- derivative of `r ↦ Φ 0 r (S r Z i)`
  have hx : HasDerivAt (fun r => S r Z i) (regularisedParticleField χ d (S s Z) i) s :=
    (hasDerivAt_pi.mp (hS.deriv s Z)) i
  have hcurve2 : HasDerivAt (fun r : ℝ => (r, S r Z i)) ((1 : ℝ), regularisedParticleField χ d (S s Z) i) s :=
    (hasDerivAt_id s).prodMk hx
  have hfin : HasDerivAt (fun r => Φ 0 r (S r Z i))
      (DG ((1 : ℝ), regularisedParticleField χ d (S s Z) i)) s :=
    HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => (r, S r Z i)) s hG hcurve2
  have hDGsplit : DG ((1 : ℝ), regularisedParticleField χ d (S s Z) i)
      = A + Ms (regularisedParticleField χ d (S s Z) i) := by
    rw [hA_def]
    show DG ((1 : ℝ), regularisedParticleField χ d (S s Z) i)
      = DG ((1 : ℝ), (0 : Phase)) + DG ((0 : ℝ), regularisedParticleField χ d (S s Z) i)
    rw [← map_add]
    congr 1
    ext <;> simp
  -- the vector identity
  set M' : Pos →L[ℝ] Phase := Ms.comp (ContinuousLinearMap.inr ℝ Pos Pos) with hM'
  have hvec : regularisedParticleField χ d (S s Z) i - V
      = ((0 : Pos), regularisedAcceleration χ d (S s Z) i
          - regularisedRieszField 2 χ d g s (position xs)) := by
    ext
    · simp [regularisedParticleField, hV_def, kernelVlasovField, hPξ, configVelocity, velocity, hxs]
    · simp [regularisedParticleField, hV_def, kernelVlasovField, hPξ, hxs]
      rfl
  have hN : (N : ℝ) ≠ 0 := by
    have : 0 < N := Fin.pos i
    exact_mod_cast this.ne'
  have hsumPos : regularisedAcceleration χ d (S s Z) i - regularisedRieszField 2 χ d g s (position xs)
      = (N : ℝ)⁻¹ • ∑ k ∈ Finset.univ.erase i,
          (regularisedKernel 2 χ d (position xs - position (S s Z k))
            - regularisedRieszField 2 χ d g s (position xs))
        - (N : ℝ)⁻¹ • regularisedRieszField 2 χ d g s (position xs) := by
    have hcard : ((Finset.univ.erase i).card : ℝ) = (N : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub (Fin.pos i), Nat.cast_one]
    have hsc : (N : ℝ)⁻¹ * ((N : ℝ) - 1) + (N : ℝ)⁻¹ = 1 := by
      have hN0 : (N : ℝ) ≠ 0 := by
        have : 0 < N := Fin.pos i
        exact_mod_cast this.ne'
      field_simp
      ring
    rw [hxs]
    unfold regularisedAcceleration
    simp only [configPosition]
    rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, hcard]
    linear_combination (norm := module) hsc • regularisedRieszField 2 χ d g s (position (S s Z i))
  have hfinal : Ms (regularisedParticleField χ d (S s Z) i - V)
      = M' (regularisedAcceleration χ d (S s Z) i - regularisedRieszField 2 χ d g s (position xs)) := by
    rw [hvec]
    rfl
  have hfinal2 : M' (regularisedAcceleration χ d (S s Z) i - regularisedRieszField 2 χ d g s (position xs))
      = (N : ℝ)⁻¹ • ∑ k ∈ Finset.univ.erase i,
          M' (regularisedKernel 2 χ d (position xs - position (S s Z k))
            - regularisedRieszField 2 χ d g s (position xs))
        - (N : ℝ)⁻¹ • M' (regularisedRieszField 2 χ d g s (position xs)) := by
    rw [hsumPos, map_sub, map_smul, map_sum, map_smul]
  have hMsf : fderiv ℝ (fun y => Φ 0 s y) (S s Z i) = Ms := hMs.fderiv
  have hsub : -Ms V + Ms (regularisedParticleField χ d (S s Z) i) = Ms (regularisedParticleField χ d (S s Z) i - V) := by
    rw [map_sub]; abel
  have h2 := hfin
  rw [hDGsplit, hAMs, hsub, hfinal, hfinal2] at h2
  have hsdeK : ∀ k, sdeK χ d g Φ s (sdeξ Φ S s Z i) (sdeξ Φ S s Z k)
      = M' (regularisedKernel 2 χ d (position xs - position (S s Z k))
            - regularisedRieszField 2 χ d g s (position xs)) := by
    intro k
    simp only [sdeK, sdeξ, sdyX, hR, hMsf]
    rfl
  have hsdeE : sdeE χ d g Φ s (sdeξ Φ S s Z i) = M' (regularisedRieszField 2 χ d g s (position xs)) := by
    simp only [sdeE, sdeξ, hR, hMsf]
    rfl
  convert h2 using 1
  all_goals (try rfl)
  all_goals (simp only [hsdeK, hsdeE]; try rfl)

end RieszChaos.ProofsB
