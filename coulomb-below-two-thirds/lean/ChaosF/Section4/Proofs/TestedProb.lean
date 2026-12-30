module
public import ChaosF.Gen.DensBasicF
public import ChaosF.Section4.FrameDefs
public import ChaosF.Section2.Proofs.LikLikelihoodTransfer
public import ChaosF.Section4.Proofs.BaseLik

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Filter Asymptotics
open ChaosF.BarrierProofs
open scoped ENNReal Topology

theorem polynomial_paid_by_confidence (mt : ℕ) (b : ℝ) (hb : 0<b) :
    ∃ N₀ : ℕ, ∀ N≥N₀, (N:ℝ)^mt≤Real.exp (b*likelihoodScale N) := by
  let γ : ℝ := 100315*eta
  have hγ : 0<γ := by dsimp [γ,eta]; norm_num
  have hpow := (isLittleO_rpow_exp_pos_mul_atTop ((mt:ℝ)/γ) hb).comp_tendsto (tendsto_rpow_atTop hγ)
  have he := hpow.bound (c := 1) (by norm_num)
  have hnat : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have he' := hnat.eventually he
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (he'.and (eventually_ge_atTop 1))
  refine ⟨N₀,fun N hN => ?_⟩
  obtain ⟨hh,hn⟩ := hN₀ N hN
  have hn' : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  change ‖((N:ℝ)^γ)^((mt:ℝ)/γ)‖≤1*‖Real.exp (b*(N:ℝ)^γ)‖ at hh
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),one_mul,
    ←Real.rpow_mul hn'.le,show γ*((mt:ℝ)/γ)=(mt:ℝ) by field_simp,Real.rpow_natCast] at hh
  exact hh

theorem tested_core_flowKernel (ζ : ℝ → ℝ) (hζ : Cutoff ζ) {ε : ℝ} (hε : 0<ε) :
    General.FlowKernel (coreForce ζ ε) :=
  ChaosF.BarrierProofs.bf_barrierForce_of_formula (coreForce ζ ε) sigmaStar
    (by unfold sigmaStar eta; norm_num) (by unfold sigmaStar eta; norm_num) ζ hζ ε hε.le
    (fun x => by
      rw [if_neg hε.ne']
      unfold coreForce coreProfile
      rfl)

theorem tested_prob_proof (pad Cf cf B a : ℝ) (hB : 0 < B) (ha : B + 1 ≤ a) (mt : ℕ) :
    ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ Q : (ℝ → Config N) → ℝ → Prop, Tested E a mt Q →
      productLaw E.f 0 N {Z₀ | ∃ te ∈ obsMesh E.T N, te ≤ General.stopTime (E.K N) E.f E.T (B * likelihoodScale N) Z₀ ∧ ¬ Q (fun t => particleFlow E.ζ E.β t Z₀) te} ≤
        ENNReal.ofReal (Real.exp (-(a - B - 1 / 2) * likelihoodScale N)) := by
  classical
  obtain ⟨N₀,hpoly⟩ := polynomial_paid_by_confidence mt (1/2) (by norm_num)
  refine ⟨N₀,?_⟩
  intro E hE N hN₀ hN Q hQ
  have hn : 1≤N := by omega
  have hn0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hp : 0<likelihoodScale N := by unfold likelihoodScale; positivity
  let K := E.K N
  let p := likelihoodScale N
  let μ := productLaw E.f 0 N
  let σ := General.stopTime (N := N) K E.f E.T (B*p)
  have hK : General.FlowKernel K := tested_core_flowKernel E.ζ hE.cut (Real.rpow_pos_of_pos hn0 _)
  have hflow := bf_flow_general K hK N hn
  have hgoodm : MeasurableSet (General.goodInitial (N:=N) K) := hflow.1
  have hgoodvol : volume (General.goodInitial (N:=N) K)ᶜ=0 := hflow.2.1
  have hmem0 : (0:ℝ)∈paddedWindow E.T pad := ⟨by linarith [hE.data.pad_pos],by linarith [hE.data.pad_pos,hE.data.T_pos]⟩
  have hm0 : Measurable (E.f 0) := (dns_slice_cont hE.data hmem0).measurable
  have hμgood : μ (General.goodInitial (N:=N) K)ᶜ=0 := by
    have hμ : μ≪(volume : Measure (Config N)) := by
      rw [show μ=volume.withDensity (fun Z : Config N => ∏ i, ENNReal.ofReal (E.f 0 (Z i))) from CoulombCutoff.initialLaw_eq_withDensity hm0]
      exact withDensity_absolutelyContinuous _ _
    exact hμ hgoodvol
  obtain ⟨T,G,hcard,hG,himpl⟩ := hQ
  let Bad := fun s : ℝ => {Z : Config N | s≤σ Z ∧ General.flow K s Z ∈ (G s)ᶜ}
  have hBad (s : ℝ) (hs : s∈T) : μ (Bad s)≤ENNReal.ofReal (Real.exp (-(a-B)*p)) := by
    have hh := bl_lt hK (mul_pos hB hp) hE.data hn (hG s hs).1 (G s)ᶜ
    refine hh.trans ?_
    calc
      _ ≤ ENNReal.ofReal (Real.exp (B*p))*ENNReal.ofReal (Real.exp (-a*p)) := by
        gcongr
        simpa only [one_mul] using (hG s hs).2.2
      _ = _ := by rw [←ENNReal.ofReal_mul (Real.exp_pos _).le,←Real.exp_add]; congr 2; ring
  have hcover :
      {Z₀ : Config N | ∃ te∈obsMesh E.T N, te≤σ Z₀ ∧ ¬ Q (fun t => particleFlow E.ζ E.β t Z₀) te} ⊆
        (General.goodInitial K)ᶜ ∪ ⋃ s∈T, Bad s := by
    intro Z hZ
    by_cases hz : Z∈General.goodInitial K
    · right
      rcases hZ with ⟨te,hte,hstop,hbad⟩
      have hsol : E.Solution (fun t => particleFlow E.ζ E.β t Z) := by
        have hh := (bf_chosen_entire hz).2
        exact hh
      by_contra hnot
      apply hbad
      refine himpl te hte _ hsol ?_
      intro s hs hst
      by_contra hfail
      apply hnot
      exact mem_iUnion.mpr ⟨s,mem_iUnion.mpr ⟨hs,⟨hst.trans hstop,hfail⟩⟩⟩
    · exact Or.inl hz
  calc
    _ ≤ μ ((General.goodInitial K)ᶜ ∪ ⋃ s∈T, Bad s) := measure_mono hcover
    _ ≤ μ (General.goodInitial K)ᶜ + μ (⋃ s∈T, Bad s) := measure_union_le _ _
    _ = _ := by rw [hμgood,zero_add]
    _ ≤ ∑ s∈T, μ (Bad s) := measure_biUnion_finset_le T Bad
    _ ≤ ∑ _s∈T, ENNReal.ofReal (Real.exp (-(a-B)*p)) := Finset.sum_le_sum hBad
    _ = ENNReal.ofReal ((T.card:ℝ)*Real.exp (-(a-B)*p)) := by
      rw [Finset.sum_const,nsmul_eq_mul,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (Real.exp (p/2)*Real.exp (-(a-B)*p)) := by
      apply ENNReal.ofReal_le_ofReal
      gcongr
      have hh := hpoly N hN₀
      rw [show (1/2:ℝ)*likelihoodScale N=p/2 by dsimp [p]; ring] at hh
      exact hcard.trans hh
    _ = _ := by rw [←Real.exp_add]; congr 2; ring

end ChaosF.Proofs
