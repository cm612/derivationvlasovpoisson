module
public import RieszChaos.ProofsB.Mid.MidIndependentActualResidual
public import RieszChaos.ProofsB.Mid.MidIndependentCenteredSplit
public import RieszChaos.ProofsB.Mid.MidIndependentPairActual
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
/-- The normalized distinct triple sum of a two-mark derivative
against a two-mark force. -/
noncomputable def midForceTriple {N : ℕ} (g : Phase → Phase → (Pos →L[ℝ]ℝ)) (U : Phase → Phase → Pos) (X : Config N) : ℝ :=
  ((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>g (X i) (X j) (U (X i) (X k)))

/-- The physical linear derivative row. -/
noncomputable def midPrimitiveG (p : Phase → Phase → ℝ) (i j : Phase) : Pos →L[ℝ]ℝ :=
  fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2

/-- Exact distribution of the three omitted force pieces over the
normalized distinct triple sum. -/
theorem mid_force_triple_add_three {N : ℕ} (g : Phase → Phase → (Pos →L[ℝ]ℝ)) (U V W : Phase → Phase → Pos) (X : Config N) :
    midForceTriple g (fun i k=>U i k+V i k+W i k) X=midForceTriple g U X+midForceTriple g V X+midForceTriple g W X := by
  unfold midForceTriple
  rw [←mul_add,←mul_add]
  congr 1
  unfold midTripleSum
  simp_rw [←sum_add_distrib]
  refine sum_congr rfl (fun i _=>sum_congr rfl (fun j _=>sum_congr rfl (fun k _=>?_)))
  split_ifs <;> simp [map_add]
/-- Exact independent residual as the five physical contributions.
The identity holds almost everywhere against the original law, not
just on an unspecified set or a changed product measure. -/
theorem mid_independent_five_identity {N : ℕ} {α T h r c B ν : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hα2 : α ≤ 2) (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (hr : 0<r) (hh : 0<h) (hc : 0<c) (hcB : c ≤ B) (hB1 : B ≤ 1) (hν : 0<ν)
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow α S) {s : ℝ} (hs : s∈Icc 0 T) :
    let p := shlP T h α χ r f Φ s
    let g := midPrimitiveG p
    let R := centredKernel α f χ B c ν Φ s s
    let E (i : Phase) := rieszField α f s (position i)
    let K (i k : Phase) := rieszKernel α (position i-position k)
    let μ := vlasovMeasure f s
    let U₀ (i k : Phase) := regularisedKernel α χ B (i.1-k.1)
    let U₁ (i k : Phase) := χ (‖i.1-k.1‖/c)•rieszKernel α (i.1-k.1)
    let U₂ (i k : Phase) := χ (‖i.2-k.2‖/ν)•midAnnulusSpace α χ c B (i.1-k.1)
    let ctr (U : Phase → Phase → Pos) (i k : Phase) := U i k-∫ y,U i y ∂μ
    ∀ᵐ X : Config N ∂(productLaw f s N),
    particleTransportDerivative T S (mshPClamp T h (shellSymmetrisedKernel α χ r f) Φ) s X+
      pairKernelAverage (shellSymmetrisedKernel α χ r f s) X-midRetainedTerm p R X =
    pairKernelAverage (fun i j=>h⁻¹*shlHint T h α χ r f Φ s i j) X+
      midOrderedPair g (fun i j=>K i j-2•E i) X+
      midForceTriple g (ctr U₀) X+midForceTriple g (ctr U₁) X+midForceTriple g (ctr U₂) X := by
  intro p g R E K μ U₀ U₁ U₂ ctr
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  have hnull : productLaw f s N (collisionSet N)=0 :=
    productMeasure_collisionSet_eq_zero (hb.schwartz.contDiff s hs').continuous.measurable N
  have hae : ∀ᵐ X : Config N ∂(productLaw f s N),IsCollisionFree X := by
    rw [ae_iff]
    refine measure_mono_null ?_ hnull
    intro X hX
    exact Classical.byContradiction (fun hc=>hX ((isCollisionFree_iff_not_mem_collisionSet X).mpr hc))
  filter_upwards [hae] with X hX
  have H := mid_independent_actual_residual (c:=c) (B:=B) (ν:=ν) hα hb hframe hχ hr hh hS hs X hX
  have hsplit (i k : Phase) : K i k-E i-R i k=ctr U₀ i k+ctr U₁ i k+ctr U₂ i k :=
    mid_independent_centered_split hα hα2 hb hframe hχ hc hcB hB1 hν hs' i k
  change _=pairKernelAverage (fun i j=>h⁻¹*shlHint T h α χ r f Φ s i j) X+
    midOrderedPair g (fun i j=>K i j-2•E i) X+midForceTriple g (fun i k=>K i k-E i-R i k) X at H
  rw [show (fun i k=>K i k-E i-R i k)=(fun i k=>ctr U₀ i k+ctr U₁ i k+ctr U₂ i k) from funext fun i=>funext (hsplit i),mid_force_triple_add_three] at H
  linarith only [H]
end RieszChaos.ProofsB
