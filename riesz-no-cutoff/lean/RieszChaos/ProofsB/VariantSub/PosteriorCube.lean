module

public import RieszChaos.Proofs.PosteriorSelectedRow
public import RieszChaos.ProofsB.VariantSub.PosteriorGlobal

/-! # Posterior estimates for a general Riesz flow

Adapted from the corresponding posterior lemmas in Information and Proofs.
Only the measurable, volume-preserving flow and its inverse are used.
-/

/-! The Team C posterior argument, with its precise flow interface valid also for positive cutoff radii. -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Filter Matrix Proofs
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder Topology



set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 750000 in
theorem variantSub_posteriorCubeBound {ell N k : ℕ}
    (hk : k≤N) (S : ℝ→Config N→Config N) (D : ParameterizedLaw ell)
    (a t : ℝ) (ha : 0<a) (hS : VariantPosteriorFlow S)
    (hD : PosteriorDensityAssumptions D a N t)
    (m : ℕ) (Cstar : ℝ) (hCs : 0<Cstar) (hder : PosteriorDerivativeBounds D a N t m Cstar)
    (o : Euc ell) (d b : ℝ) (hd : 0<d) (hb : 0<b) (hr : 0<d-b)
    (hsub : cube o d ⊆ doubledParameterBox a ell)
    (c C G K ε δ : ℝ) (hc : 0<c) (hC : 0<C) (hN : 0<N)
    (hG : 0<G) (hK : 0≤K) (hGscale : G=2*(N:ℝ)^((51:ℝ)/100))
    (htrim : G/((N:ℝ)*c)≤b/2)
    (hε : 6*(G+K*(ell:ℝ)^2*d)*(ell:ℝ)*d^2≤ε)
    (hδ : δ≤1-(ell:ℝ)*((N:ℝ)*c)⁻¹/(b/2)^2) (hδpos : 0<δ)
    (hthird : (N:ℝ)*Cstar*(m:ℝ)^27≤K)
    (B₀ B₁ : Euc ell → Mat ell)
    (hB₀ : B₀=fisherInitial D a) (hB₁ : B₁=fun x => posteriorP N k • fisherTime D a N t x)
    (hB₀c : ContinuousOn B₀ (doubledParameterBox a ell))
    (hB₁c : ContinuousOn B₁ (doubledParameterBox a ell))
    (hspec₀ : matrixSpectralBounds c C (B₀ o)) (hspec₁ : matrixSpectralBounds c C (B₁ o))
    (hvar₀ : ∀ x∈cube o (d-b), (N:ℝ)*‖B₀ o-B₀ x‖≤K*(ell:ℝ)^2*d)
    (hvar₁ : ∀ x∈cube o (d-b), (N:ℝ)*‖B₁ o-B₁ x‖≤K*(ell:ℝ)^2*d)
    (τ : ℝ≥0∞)
    (hbad₀ : ∀ x∈cube o (d-b),
      particleLaw (collisionFreeFlowModification S) (D.f0 x) t
        {X | ¬goodPointP0 (collisionFreeFlowModification S) D a t X x} ≤ τ)
    (hbad₁ : ∀ x∈cube o (d-b), posteriorQ D N k t x {Y | ¬goodPointP1 D a N k t Y x} ≤ τ)
    (oneSided : Bool) (hfull : oneSided=false → k=N) :
    (∫⁻ x in cube o (d-b), densityAffinity volume (marginalDensity volume (posteriorFGlobal hk S D a t ha.le) x)
      (posteriorQGlobal D N k a t ha.le x)) ≤
    (ENNReal.ofReal (Real.exp ε))*ENNReal.ofReal (Real.exp ε)*(ENNReal.ofReal δ)⁻¹*
      ENNReal.ofReal (Real.exp (-(1/(4*(1+C/c)^2*(C^2*(C/c)^2)))*
        matrixHSSq (if oneSided then matrixPositivePart (B₁ o-B₀ o) else B₁ o-B₀ o)))*
      volume (cube o d)+2*τ^((1:ℝ)/2)*volume (cube o (d-b)) := by
  classical
  let S' := collisionFreeFlowModification S
  let l₀ := fun x X => posteriorP0Log S' D t X x
  let l₁ := fun x Y => posteriorP1Log D N k t Y x
  let E₀ := globallyGoodError a ha.le l₀ B₀ (N:ℝ)
  let E₁ := globallyGoodError a ha.le l₁ B₁ (N:ℝ)
  let q := (N:ℝ)^((51:ℝ)/100)
  let A₀ : Set (Config N) := {X | retained E₀ (d-b) q o X}
  let A : Set (Config k × Config (N-k)) := (configSplitEquiv hk).symm ⁻¹' A₀
  let B : Set (Config k) := {Y | retained E₁ (d-b) q o Y}
  let f := posteriorFGlobal hk S D a t ha.le
  let g := posteriorQGlobal D N k a t ha.le
  let r := d-b
  have hsubR : cube o r ⊆ doubledParameterBox a ell := fun x hx => hsub (fun i => (hx i).trans (sub_le_self _ hb.le))
  have hcont₀ (X : Config N) : ContDiffOn ℝ 3 (fun x => l₀ x X) (doubledParameterBox a ell) :=
    productLog_contDiff D.f0 a hD.1 hder.1.1 (S' (-t) X)
  have hcont₁ (Y : Config k) : ContDiffOn ℝ 3 (fun x => l₁ x Y) (doubledParameterBox a ell) :=
    productLog_contDiff (D.qt N t) a hD.2.1 hder.2.1 Y
  have hE₀ : Measurable (Function.uncurry E₀) :=
    globallyGoodError_measurable a ha l₀ (variantSub_posteriorP0Log_mod_measurable a S D t hS hD.2.2.1) hcont₀ B₀ hB₀c _
  have hE₁ : Measurable (Function.uncurry E₁) :=
    globallyGoodError_measurable a ha l₁ (posteriorP1Log_measurable a N k D t hD.2.2.2.1) hcont₁ B₁ hB₁c _
  have hA₀ : MeasurableSet A₀ := retained_section_measurable E₀ hE₀ (d-b) q o
  have hA : MeasurableSet A := (configSplitEquiv hk).symm.measurable hA₀
  have hB : MeasurableSet B := retained_section_measurable E₁ hE₁ (d-b) q o
  have hf : Measurable (Function.uncurry f) := variantSub_posteriorFGlobal_measurable hk S D a t ha.le hS hD.2.2.1
  have hg : Measurable (Function.uncurry g) := posteriorQGlobal_measurable D N k a t ha.le hD.2.2.2.1
  have hBt₀ : (B₀ o).transpose=B₀ o := by rw [hB₀]; exact fisherInitial_transpose _ _ _
  have hBt₁ : (B₁ o).transpose=B₁ o := by rw [hB₁]; simp [Matrix.transpose_smul,fisherTime_transpose]
  have hFmass (x : Euc ell) (hx : x∈cube o d) : (∫⁻ yz, f x yz ∂(volume.prod volume))=1 := by
    have hm := density_slice_measurable D.f0 a hD.2.2.1 x (hsub hx)
    unfold f posteriorFGlobal
    rw [toDoubledSubtype_coe_of_mem a ell ha.le (hsub hx),
      split_lintegral hk _ (variantSub_measurable_posteriorFullDensity_fixed hS hm),variantSub_posteriorFullDensity_mass hS (hD.1 x (hsub hx)) hm]
  have hGmass (x : Euc ell) (hx : x∈cube o d) : (∫⁻ y, g x y)=1 := by
    unfold g posteriorQGlobal
    rw [toDoubledSubtype_coe_of_mem a ell ha.le (hsub hx)]
    exact posteriorQDensity_mass (hD.2.1 x (hsub hx)) (density_slice_measurable _ _ hD.2.2.2.1 x (hsub hx))
  have hFbad (x : Euc ell) (hx : x∈cube o r) : (∫⁻ yz in Aᶜ, f x yz ∂(volume.prod volume))≤τ := by
    have hm := density_slice_measurable D.f0 a hD.2.2.1 x (hsubR hx)
    unfold f posteriorFGlobal A
    rw [toDoubledSubtype_coe_of_mem a ell ha.le (hsubR hx),←Set.preimage_compl,
      split_lintegral_restrict hk _ (variantSub_measurable_posteriorFullDensity_fixed hS hm) A₀ᶜ hA₀.compl,
      variantSub_posteriorFullDensity_bad_mass hS (hD.1 x (hsubR hx)) hm _ hA₀.compl,
      variant_particleLaw_eq_modification S hm t]
    refine (measure_mono ?_).trans (hbad₀ x hx)
    intro X hX hg
    exact hX (retained_of_good a ha l₀ hcont₀ B₀ hB₀c _ r q hr (by positivity) o x hx hsubR X (by simpa [goodError,l₀,hB₀,goodPointP0,IsGoodPointOn,q] using hg))
  have hGbad (x : Euc ell) (hx : x∈cube o r) : (∫⁻ y in Bᶜ, g x y)≤τ := by
    unfold g posteriorQGlobal
    rw [toDoubledSubtype_coe_of_mem a ell ha.le (hsubR hx),
      posteriorQDensity_bad_mass (density_slice_measurable _ _ hD.2.2.2.1 x (hsubR hx)) _ hB.compl]
    refine (measure_mono ?_).trans (hbad₁ x hx)
    intro Y hY hg
    exact hY (retained_of_good a ha l₁ hcont₁ B₁ hB₁c _ r q hr (by positivity) o x hx hsubR Y (by simpa [goodError,l₁,hB₁,goodPointP1,IsGoodPointOn,q] using hg))
  have fit₀ (yz : Config k × Config (N-k)) (hyz : yz∈A) :
      ∃ z, LocalGaussianFit (cube o d) (fun x => maskDensity f A x yz) ((N:ℝ) • B₀ o) z
        (ENNReal.ofReal (Real.exp ε)) (ENNReal.ofReal δ) := by
    let X := (configSplitEquiv hk).symm yz
    have hyz' := hyz
    obtain ⟨n,hn⟩ := hyz
    let x := o+r • (unitCubeSample ell n : Euc ell)
    have hx := unitCubeSample_mem o r hr.le n
    have hgood : goodError (doubledParameterBox a ell) l₀ B₀ (N:ℝ) x X≤G := by
      have he : E₀ x X = goodError (doubledParameterBox a ell) l₀ B₀ (N:ℝ) x X :=
        globallyGoodError_agree a ha.le l₀ B₀ (N:ℝ) x (hsubR hx) X
      rw [←he,hGscale]
      exact hn
    obtain ⟨z,hfit⟩ := product_local_fit D.f0 a Cstar m ha hCs hD.1 hder.1 (S' (-t) X)
      B₀ o x d b hd hb hx hsub c C N G K ε δ hc hC (by exact_mod_cast hN) hG.le hK hBt₀ hspec₀ hgood (hvar₀ x hx) hthird htrim hε hδ hδpos
    refine ⟨z,hfit.congr ?_⟩
    intro η hη
    change A.indicator (f η) yz=_
    rw [Set.indicator_of_mem hyz']
    unfold f posteriorFGlobal
    rw [toDoubledSubtype_coe_of_mem a ell ha.le (hsub hη)]
    rfl
  have fit₁ (y : Config k) (hy : y∈B) :
      ∃ z, LocalGaussianFit (cube o d) (fun x => maskDensity g B x y) ((N:ℝ) • B₁ o) z
        (ENNReal.ofReal (Real.exp ε)) (ENNReal.ofReal δ) := by
    have hy' := hy
    obtain ⟨n,hn⟩ := hy
    let x := o+r • (unitCubeSample ell n : Euc ell)
    have hx := unitCubeSample_mem o r hr.le n
    have hgood : goodError (doubledParameterBox a ell) l₁ B₁ (N:ℝ) x y≤G := by
      have he : E₁ x y = goodError (doubledParameterBox a ell) l₁ B₁ (N:ℝ) x y :=
        globallyGoodError_agree a ha.le l₁ B₁ (N:ℝ) x (hsubR hx) y
      rw [←he,hGscale]
      exact hn
    have hk3 : (k:ℝ)*Cstar*(m:ℝ)^27≤K := calc
      _ ≤ (N:ℝ)*Cstar*(m:ℝ)^27 := by gcongr
      _ ≤ _ := hthird
    obtain ⟨z,hfit⟩ := product_local_fit (D.qt N t) a Cstar m ha hCs hD.2.1 hder.2 y
      B₁ o x d b hd hb hx hsub c C N G K ε δ hc hC (by exact_mod_cast hN) hG.le hK hBt₁ hspec₁ hgood (hvar₁ x hx) hk3 htrim hε hδ hδpos
    refine ⟨z,hfit.congr ?_⟩
    intro η hη
    change B.indicator (g η) y=_
    rw [Set.indicator_of_mem hy']
    unfold g posteriorQGlobal
    rw [toDoubledSubtype_coe_of_mem a ell ha.le (hsub hη)]
    unfold posteriorQDensity productDensity
    symm
    exact ENNReal.ofReal_prod_of_nonneg (fun i _ => (hD.2.1 η (hsub hη)).positive (y i) |>.le)
  haveI : SigmaFinite (volume : Measure (Config k)) := sigmaFinite_volume_config k
  haveI : SigmaFinite (volume : Measure (Config (N-k))) := sigmaFinite_volume_config (N-k)
  let T : ℝ≥0∞ := ENNReal.ofReal (Real.exp ε)*ENNReal.ofReal (Real.exp ε)*(ENNReal.ofReal δ)⁻¹*
      ENNReal.ofReal (Real.exp (-(1/(4*(1+C/c)^2*(C^2*(C/c)^2)))*
        matrixHSSq (if oneSided then matrixPositivePart (B₁ o-B₀ o) else B₁ o-B₀ o)))
  have hSub : oneSided=false → Subsingleton (Config (N-k)) := by
    intro hs
    have hk' := hfull hs
    rw [hk',Nat.sub_self]
    infer_instance
  have hrow := selected_row_affinity (volume : Measure (Config (N-k))) (cube o d) (cube_closed o d).measurableSet
    f g hf hg A B hA hB oneSided hSub (B₀ o) (B₁ o) c C (N:ℝ) hc hC (by exact_mod_cast hN)
    hBt₀ hBt₁ hspec₀ hspec₁ (ENNReal.ofReal (Real.exp ε)) (ENNReal.ofReal δ) ENNReal.ofReal_ne_top
    (ENNReal.ofReal_ne_zero_iff.mpr hδpos) ENNReal.ofReal_ne_top fit₀ fit₁
  exact fixed_cube_selected_bound (volume : Measure (Config k)) (volume : Measure (Config (N-k))) o d r (sub_le_self _ hb.le) f g hf hg A B hA hB T τ hFmass hGmass hFbad hGbad hrow

end RieszChaos.ProofsB
