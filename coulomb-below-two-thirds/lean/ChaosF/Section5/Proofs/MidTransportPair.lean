module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Gen.KernelPiece
public import ChaosF.Section5.Proofs.MidTinyTail
public import ChaosF.Section2.Proofs.LikCharacteristicsTransport
public import RepulsiveChaos.Likelihood.Outer.ExteriorPrimitive

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Filter Topology RepulsiveChaos
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false in
/-- The averaged primitive identity on each labelled reference pair, over a
closed physical step. No differentiability of the physical path is used. -/
theorem mid_transport_pair {E : Env} {pad Cf cf τ a b : ℝ} (hE : E.Good pad Cf cf)
    (ha : 0≤a) (hab : a≤b) (hb : b≤E.T) (hτ : 0<τ) (hτpad : τ≤pad/2)
    (K : Pos → Pos) (hKc : Continuous K) (hKodd : ∀ x,K (-x)= -K x)
    (M : ℝ) (hM : 0≤M) (hKb : ∀ x,‖K x‖≤M) (N : ℕ) (x y : Phase) :
    let F := fun t=>charge N*centredS E.s E.f K t (E.φ t a x) (E.φ t a y)
    let B := fun t=>primitiveBS E.s E.f E.φ K N τ t (E.φ t a x) (E.φ t a y)
    IntervalIntegrable F volume a b ∧ IntervalIntegrable B volume a b ∧
      (∫ t in a..b,F t) = primitivePS E.s E.f E.φ K N τ a x y -
        primitivePS E.s E.f E.φ K N τ b (E.φ b a x) (E.φ b a y) + ∫ t in a..b,B t := by
  let F := fun t=>charge N*centredS E.s E.f K t (E.φ t a x) (E.φ t a y)
  let B := fun t=>primitiveBS E.s E.f E.φ K N τ t (E.φ t a x) (E.φ t a y)
  let P := fun t=>primitivePS E.s E.f E.φ K N τ t (E.φ t a x) (E.φ t a y)
  have hp := hE.data.pad_pos
  have haw : a∈paddedWindow E.T pad := ⟨by linarith,by linarith⟩
  have hsub : Icc a b⊆Icc 0 E.T := Icc_subset_Icc ha hb
  have hcov (t : ℝ) (ht : t∈Icc 0 E.T) : Icc t (t+τ)⊆paddedWindow E.T pad := by
    intro u hu
    exact ⟨by linarith [ht.1,hu.1],by linarith [ht.2,hu.2]⟩
  have hw (t : ℝ) (ht : t∈Icc a b) : t∈paddedWindow E.T pad :=
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have htrans : TransportsReference E.T pad E.f E.φ := by
    refine ⟨hE.flow,?_⟩
    intro t ht s hs
    obtain ⟨φD,hφD,hD⟩ := dns_referenceFlow_exists_proof hE.data
    rw [lk_ct_eq_reference hE.data hE.flow hφD hs ht]
    exact (hD s hs t ht).2
  have hcontF : ContinuousOn F (Icc a b) := continuousOn_const.mul
    ((gen_G_continuousOn hE.data.toDensData hE.vel hKc hKodd hKb hM hE.flow haw x y).mono hw)
  have hcontB : ContinuousOn B (Icc a b) := by
    have hJ := (gen_primitive_joint hE.data.toDensData hE.vel htrans hKc hKodd hM hKb hτ hcov N).2
    have hx (z : Phase) : ContinuousOn (fun t=>E.φ t a z) (Icc a b) :=
      hE.flow.joint_continuous.comp ((continuous_id.prodMk (continuous_const.prodMk continuous_const)).continuousOn)
        (fun t ht=>⟨hw t ht,haw,mem_univ z⟩)
    have hh := hJ.comp_continuousOn (continuousOn_id.prodMk ((hx x).prodMk (hx y)))
    apply hh.congr
    intro t ht
    simp only [Function.comp_def, B, id_eq, tpClamp_of_mem (hsub ht)]
  have hder (t : ℝ) (ht : t∈Icc a b) : HasDerivAt P (-F t+B t) t := by
    have hd := (gen_prim_deriv hE.data.toDensData hE.vel hKc hKodd hKb hM hE.flow hτ (hw t ht)
      (hcov t (hsub ht)) (E.φ t a x) (E.φ t a y)).const_mul (charge N)
    have hd' : HasDerivAt (fun u=>primitivePS E.s E.f E.φ K N τ u
          (E.φ u t (E.φ t a x)) (E.φ u t (E.φ t a y))) (-F t+B t) t := by
      convert hd using 1
      · rfl
      · unfold F B primitiveBS
        ring
    apply hd'.congr_of_eventuallyEq
    have hOpen : paddedWindow E.T pad ∈ 𝓝 t := isOpen_Ioo.mem_nhds (hw t ht)
    filter_upwards [hOpen] with u hu
    dsimp only [P]
    rw [hE.flow.comp u hu t (hw t ht) a haw x,hE.flow.comp u hu t (hw t ht) a haw y]
  have hFI : IntervalIntegrable F volume a b := hcontF.intervalIntegrable_of_Icc hab
  have hBI : IntervalIntegrable B volume a b := hcontB.intervalIntegrable_of_Icc hab
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (fun t ht=>(hder t ht).continuousAt.continuousWithinAt)
    (fun t ht=>hder t (Ioo_subset_Icc_self ht)) (hFI.neg.add hBI)
  change (∫ t in a..b,(-F) t+B t)=_ at hFTC
  rw [intervalIntegral.integral_add hFI.neg hBI] at hFTC
  change (∫ t in a..b,-F t)+(∫ t in a..b,B t)=_ at hFTC
  rw [intervalIntegral.integral_neg] at hFTC
  have hPA : P a=primitivePS E.s E.f E.φ K N τ a x y := by
    unfold P
    rw [hE.flow.self a haw x,hE.flow.self a haw y]
  rw [hPA] at hFTC
  refine ⟨hFI,hBI,?_⟩
  change (∫ t in a..b,F t) = _ - P b + _
  linarith
end ChaosF.Proofs
