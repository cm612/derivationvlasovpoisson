module

public import RieszChaos.ProofsB.Cut.AsmNewtonJet

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory

set_option maxHeartbeats 650000 in
/-- Differentiating the absolute-time path in the moving frame gives the
corrected space-time generator, including its within-interval time derivative. -/
theorem cut_asm_path_jet {N : ℕ} {α T s u : ℝ} (hT : 0 < T)
    (hs : s ∈ profileTimeInterval T) (Z : Config N)
    {F : ℝ × ℝ × Config N → Phase} (hF : DifferentiableAt ℝ F (u,s,Z)) :
    let V := RieszChaos.rieszParticleField α Z
    fderiv ℝ (fun x : ℝ × Config N => F (s+u-x.1,x.1,x.2)) (s,Z) (1,V) =
      S10Corrected.mathcalTs α T N s u Z (fun t v W => F (v,t,W)) := by
  intro V
  let L := fderiv ℝ F (u,s,Z)
  have hs₀ : s+u-s = u := by ring
  have hsDiff : UniqueDiffWithinAt ℝ (profileTimeInterval T) s :=
    uniqueDiffOn_Icc (show (0:ℝ) < T+1 by linarith) s hs
  let I : (ℝ × Config N) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (Config N)
  let J : (ℝ × Config N) →L[ℝ] (ℝ × Config N) := ContinuousLinearMap.id ℝ _
  have hι : HasFDerivAt (fun x : ℝ × Config N => (s+u-x.1,x)) ((-I).prod J) (s,Z) :=
    (((I.hasFDerivAt (x := (s,Z))).const_sub (s+u))).prodMk (hasFDerivAt_id (s,Z))
  have hF' : HasFDerivAt F L (s+u-s,s,Z) := by rw [hs₀]; exact hF.hasFDerivAt
  have houter := hF'.comp (f := fun x : ℝ × Config N => (s+u-x.1,x)) (s,Z) hι
  change HasFDerivAt (fun x : ℝ × Config N => F (s+u-x.1,x.1,x.2)) _ (s,Z) at houter
  rw [houter.fderiv]
  change L (-1,1,V) = _
  let K : Config N →L[ℝ] (ℝ × ℝ × Config N) :=
    (0 : Config N →L[ℝ] ℝ).prod ((0 : Config N →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _))
  have hk : HasFDerivAt (fun W : Config N => (u,s,W)) K Z :=
    (hasFDerivAt_const u Z).prodMk ((hasFDerivAt_const s Z).prodMk (hasFDerivAt_id Z))
  have hx := hF.hasFDerivAt.comp Z hk
  have hTime : HasDerivAt (fun t : ℝ => (u,t,Z)) (0,1,0) s :=
    (hasDerivAt_const s u).prodMk ((hasDerivAt_id s).prodMk (hasDerivAt_const s Z))
  have ht := hF.hasFDerivAt.comp_hasDerivAt s hTime
  have hOffset : HasDerivAt (fun v : ℝ => (v,s,Z)) (1,0,0) u :=
    (hasDerivAt_id u).prodMk ((hasDerivAt_const u s).prodMk (hasDerivAt_const u Z))
  have hu := hF.hasFDerivAt.comp_hasDerivAt u hOffset
  unfold S10Corrected.mathcalTs
  change L (-1,1,V) = S10.phaseNewtonGenerator α N Z (F ∘ fun W => (u,s,W)) +
    derivWithin (F ∘ fun t => (u,t,Z)) (profileTimeInterval T) s -
    deriv (F ∘ fun v => (v,s,Z)) u
  rw [cut_asm_newton_jet hx.differentiableAt,hx.fderiv,ht.hasDerivWithinAt.derivWithin hsDiff,hu.deriv]
  change L (-1,1,V) = L (0,0,V) + L (0,1,0) - L (1,0,0)
  rw [← map_add,← map_sub]
  congr 1 <;> simp

end RieszChaos.ProofsB
