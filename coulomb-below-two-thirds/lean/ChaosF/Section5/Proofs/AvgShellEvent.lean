module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section5.Proofs.AvgShellGLZ
public import ChaosF.Section5.Proofs.AvgScaleArithmetic
public import ChaosF.Gen.EnvVel
public import ChaosF.Gen.KernelPiece

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory CoulombCutoff RepulsiveChaos
open scoped ENNReal

noncomputable def avgShellThreshold (N : ℕ) : ℝ :=
  likelihoodScale N*scTau N*(N:ℝ)^(-2*eta)

/-- Each normalized weighted shell has a pair-sum test with confidence
(a+2)p, strong enough to sum a logarithmic number of shells. -/
theorem avg_shell_event (T pad C c a B : ℝ) (ha : 0<a) (hB : 0<B) :
    ∃ N₀ : ℕ,∀ E : Env,E.Good pad C c → E.T=T →
      ∀ N : ℕ,N₀≤N → 2≤N → ∀ t∈Icc 0 T,
      ∀ r : ℝ,scRho N≤r → r≤scTau N →
      ∀ K : Pos → Pos,Continuous K → (∀ x,K (-x)= -K x) →
      (∀ x,‖K x‖≤B/r^2) → (∀ x,8*r<‖x‖ → K x=0) →
      ∀ w : ℝ → ℝ,Continuous w → (∀ u∈Icc 0 (scTau N),|w u|≤1) →
      let H := gen_pcI E.s E.f E.φ K t (scTau N) w
      let X := fun Z : Config N=>charge N*pairSum Finset.univ H Z
      Measurable X ∧ productLaw E.f t N {Z | avgShellThreshold N≤|X Z|}≤
        ENNReal.ofReal (Real.exp (-(a+2)*likelihoodScale N)) := by
  obtain ⟨M,hM,N₁,hMom⟩ := avg_shell_moments T pad C c
  obtain ⟨N₂,hArith⟩ := avg_glz_scale (a+2) (pcCg*(M*B)) (by linarith) (by positivity [pcCg_pos])
  refine ⟨max N₁ N₂,?_⟩
  intro E hE hT N hN h2 t ht r hρr hrτ K hc ho hb hSupp w hw hw1
  let τ := scTau N
  let ρ := scRho N
  let p := likelihoodScale N
  let q := (a+2)*p
  let H := gen_pcI E.s E.f E.φ K t τ w
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hp1 : 1≤p := by
    unfold p likelihoodScale
    exact Real.one_le_rpow (by exact_mod_cast (show 1≤N by omega)) (by norm_num [eta])
  have hq : 2≤q := by dsimp [q]; nlinarith [mul_le_mul_of_nonneg_left hp1 (show 0≤a+2 by positivity)]
  have hρ : 0<ρ := Real.rpow_pos_of_pos hn _
  have hτ : 0<τ := Real.rpow_pos_of_pos hn _
  have hr : 0<r := hρ.trans_le hρr
  obtain ⟨hm,hs,hz,hpt,hrow⟩ := hMom E hE hT N (by omega) h2 t ht r hr hrτ K hc ho B hB hb hSupp w hw hw1
  have htW : t∈paddedWindow E.T pad := by
    rw [hT]
    exact ⟨by linarith [ht.1,hE.data.pad_pos],by linarith [ht.2,hE.data.pad_pos]⟩
  haveI : IsProbabilityMeasure (markLaw E.f t) := (dns_markLaw_facts hE.data.toDensData t htW).1
  haveI : IsProbabilityMeasure (productLaw E.f t N) := by
    change IsProbabilityMeasure (Measure.pi fun _ : Fin N=>markLaw E.f t)
    infer_instance
  have hG := avg_shell_glz (markLaw E.f t) N (by omega) q τ ρ r (M*B) hq hτ hρ hρr hrτ
    (by positivity) H hm hs hz hpt hrow
  let X := fun Z : Config N=>charge N*pairSum Finset.univ H Z
  have hXm : Measurable X := measurable_const.mul (pc_pairSum_meas hm)
  have he : X=(fun Z : Config N=>(N:ℝ)⁻¹*∑ i,∑ j ∈ Finset.Ioi i,H (Z i) (Z j)) := by
    funext Z
    unfold X charge pairSum
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    ext j
    simp
  have hX := hG
  rw [← he] at hX
  have hT : 0<avgShellThreshold N := by unfold avgShellThreshold; positivity
  have har := hArith N (by omega) h2
  have hXbound : eLpNorm X (ENNReal.ofReal q) (productLaw E.f t N) ≤
      ENNReal.ofReal (avgShellThreshold N/Real.exp 1) := by
    refine hX.trans (ENNReal.ofReal_le_ofReal ?_)
    apply (le_div_iff₀ (Real.exp_pos 1)).mpr
    exact har
  refine ⟨hXm,?_⟩
  change productLaw E.f t N {Z | avgShellThreshold N≤|X Z|}≤ENNReal.ofReal (Real.exp (-(a+2)*p))
  rw [show -(a+2)*p = -q from by unfold q; ring]
  exact pc_markov_bound (productLaw E.f t N) hXm (by linarith) hT hXbound

end ChaosF.Proofs
