module
public import RieszChaos.ProofsB.Mid.MidN6TotalSum
public import RieszChaos.ProofsB.Mid.MidN6GroupIdentity
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Finset
open scoped ENNReal InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
/-- Exact total coefficient accounting for N6 after grouping. L is
the first norm of the grouped linear term, R the per-quadruple
first norm of the true remainder (already including N⁻²). -/
theorem mid_N6_total_of_bounds {μ : Measure Phase} [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 0<N) (A F : Phase→Phase→Pos) (g : Phase→Phase→Pos)
    (sourceJ : Bool)
    (hAm : Measurable (Function.uncurry A)) (hFm : Measurable (Function.uncurry F))
    (hgm : Measurable (Function.uncurry g))
    (hDgm : Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>g (q.1.1,v) q.2) q.1.2))
    {L R : ℝ} (hL : 0≤L) (hR : 0≤R)
    (hLin : ∀ i j m : Fin N,i≠j→i≠m→j≠m→
      (∫⁻ Z : Config N,ENNReal.ofReal |⟪fderiv ℝ (fun v : Pos=>g ((Z i).1,v) (Z j)) (Z i).2
        (∑ k∈Finset.univ \ {i,j,m},A (Z i) (Z k)),F (if sourceJ then Z j else Z i) (Z m)⟫_ℝ|
        ∂(Measure.pi fun _ : Fin N=>μ))≤ENNReal.ofReal L)
    (hRem : ∀ i j m k : Fin N,i≠j→i≠m→j≠m→k∉({i,j,m}:Finset (Fin N))→
      (∫⁻ Z : Config N,ENNReal.ofReal |⟪g ((Z i).1,(Z i).2+(N:ℝ)⁻¹•A (Z i) (Z k)) (Z j)-g (Z i) (Z j)-
        fderiv ℝ (fun v : Pos=>g ((Z i).1,v) (Z j)) (Z i).2 ((N:ℝ)⁻¹•A (Z i) (Z k)),F (if sourceJ then Z j else Z i) (Z m)⟫_ℝ|
        ∂(Measure.pi fun _ : Fin N=>μ))≤ENNReal.ofReal R) :
    (∫⁻ Z : Config N,ENNReal.ofReal |((N:ℝ)^2)⁻¹*midTripleSum (fun i j m=>∑ k∈Finset.univ \ {i,j,m},
        ⟪g ((Z i).1,(Z i).2+(N:ℝ)⁻¹•A (Z i) (Z k)) (Z j)-g (Z i) (Z j),F (if sourceJ then Z j else Z i) (Z m)⟫_ℝ)|
        ∂(Measure.pi fun _ : Fin N=>μ))≤ENNReal.ofReal (L+(N:ℝ)^2*R) := by
  let ρ := Measure.pi fun _ : Fin N=>μ
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  let a (i k : Fin N) (Z : Config N) := A (Z i) (Z k)
  let c (i j m : Fin N) (Z : Config N) := F (if sourceJ then Z j else Z i) (Z m)
  let d (i j : Fin N) (Z : Config N) := fderiv ℝ (fun v : Pos=>g ((Z i).1,v) (Z j)) (Z i).2
  let t (i k : Fin N) (Z : Config N) := (N:ℝ)⁻¹•a i k Z
  let diff (i j k : Fin N) (Z : Config N) := g ((Z i).1,(Z i).2+t i k Z) (Z j)-g (Z i) (Z j)
  let rem (i j k : Fin N) (Z : Config N) := diff i j k Z-d i j Z (t i k Z)
  let LL (i j m : Fin N) (Z : Config N) := ⟪d i j Z (∑ k∈Finset.univ \ {i,j,m},a i k Z),c i j m Z⟫_ℝ
  let RR (i j m k : Fin N) (Z : Config N) := ⟪rem i j k Z,c i j m Z⟫_ℝ
  let RG (i j m : Fin N) (Z : Config N) := ∑ k∈Finset.univ \ {i,j,m},RR i j m k Z
  have hmap (i k : Fin N) : Measurable (fun Z : Config N=>(Z i,Z k)) := (measurable_pi_apply i).prodMk (measurable_pi_apply k)
  have ham (i k : Fin N) : Measurable (a i k) := hAm.comp (hmap i k)
  have hcm (i j m : Fin N) : Measurable (c i j m) := by
    cases sourceJ
    · exact hFm.comp (hmap i m)
    · exact hFm.comp (hmap j m)
  have hdm (i j : Fin N) : Measurable (d i j) := hDgm.comp (hmap i j)
  have htm (i k : Fin N) : Measurable (t i k) := (measurable_const (a:=(N:ℝ)⁻¹)).smul (ham i k)
  have hdiffm (i j k : Fin N) : Measurable (diff i j k) := by
    have hmap' : Measurable (fun Z : Config N=>(((Z i).1,(Z i).2+t i k Z),Z j)) :=
      ((measurable_pi_apply i).fst.prodMk ((measurable_pi_apply i).snd.add (htm i k))).prodMk (measurable_pi_apply j)
    exact (hgm.comp hmap').sub (hgm.comp (hmap i j))
  have hRemm (i j k : Fin N) : Measurable (rem i j k) :=
    (hdiffm i j k).sub ((continuous_fst.clm_apply continuous_snd).measurable.comp ((hdm i j).prodMk (htm i k)))
  have hLLm (i j m : Fin N) : Measurable (LL i j m) := by
    have hs : Measurable (fun Z : Config N=>∑ k∈Finset.univ \ {i,j,m},a i k Z) := Finset.measurable_sum _ (fun k _=>ham i k)
    have hm : Measurable (fun Z : Config N=>(d i j Z,∑ k∈Finset.univ \ {i,j,m},a i k Z)) := (hdm i j).prodMk hs
    have hApp : Measurable (fun Z : Config N=>d i j Z (∑ k∈Finset.univ \ {i,j,m},a i k Z)) := (continuous_fst.clm_apply continuous_snd).measurable.comp hm
    exact hApp.inner (hcm i j m)
  have hRRm (i j m k : Fin N) : Measurable (RR i j m k) := (hRemm i j k).inner (hcm i j m)
  have H := mid_N6_total_sum (ρ:=ρ) hN LL RR hLLm hRRm hL hR hLin hRem
  let Ltot (Z : Config N) := midTripleSum (fun i j m=>LL i j m Z)
  let Rtot (Z : Config N) := midTripleSum (fun i j m=>RG i j m Z)
  have heq (Z : Config N) : midTripleSum (fun i j m=>∑ k∈Finset.univ \ {i,j,m},⟪diff i j k Z,c i j m Z⟫_ℝ) =
    (N:ℝ)⁻¹*Ltot Z+Rtot Z := mid_N6_group_identity A F g Z sourceJ
  change (∫⁻ Z,ENNReal.ofReal |((N:ℝ)^2)⁻¹*midTripleSum (fun i j m=>∑ k∈Finset.univ \ {i,j,m},⟪diff i j k Z,c i j m Z⟫_ℝ)| ∂ρ)≤_
  simp_rw [heq]
  exact H
end RieszChaos.ProofsB
