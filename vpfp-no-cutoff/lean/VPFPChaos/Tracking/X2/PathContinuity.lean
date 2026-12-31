module

public import VPFPChaos.Tracking.X2.MartingaleComp
public import VPFPChaos.Infra.Dynkin.GenK
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# X2: sample-path continuity of the pathwise martingale functionals

This file proves the a.e. continuity input used by the martingale majorants of
`MartingaleMajorant.lean` and by the two martingale `trkX2PartBound` adapters.

The pathwise functional `trkX2_mart ν f Z t = f (Z t) - f (Z 0) -
∫_0^t genK ν f (Z s) (forceC N (Z s)) ds` is continuous on `[0,T]` whenever
`Z` is continuous without collisions on `[0,T]` and `f` is `C²` at every point
of the path.  The local `C²` regularity of `sqrt(H_J)` and `sqrt(1 + E)` away
from collisions is proved directly from the finite sums of pairwise inverse
distances defining `trkX2_H` and `trkX2_energyR`.  It is transferred to the
globally defined generator `genK` by a smooth cutoff extension of the local
`C²` function and the identity `trkX2_genK_congr_nhds`.

The stochastic inputs are only `IsSol` (continuity and no collision of `Z`);
`IsRef` is not involved because neither pathwise martingale functional depends
on the reference process.  Intersecting with `Solves` gives the almost-everywhere
statements under `sampleLaw`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open VPFPChaos.Tracking VPFPChaos.Tracking.Interface CoulombCutoff MeasureTheory
  ProbabilityTheory Set Classical Filter Topology Metric
open scoped NNReal ENNReal

/-- The generator `genK` depends only on the germ of `f` at `z`. -/
lemma trkX2_genK_congr_nhds {N : ℕ} {f g : Config N → ℝ} {z : Config N}
    (hfg : f =ᶠ[𝓝 z] g) (σ : ℝ) (β : Fin N → Pos) :
    VPFPChaos.Dynkin.genK σ f z β = VPFPChaos.Dynkin.genK σ g z β := by
  have hsliceX : ∀ i : Fin N,
      gradient (fun x : Pos => f (Function.update z i (x, (z i).2))) (z i).1 =
      gradient (fun x : Pos => g (Function.update z i (x, (z i).2))) (z i).1 := by
    intro i
    have hcont0 : ContinuousAt (fun x : Pos => Function.update z i (x, (z i).2)) (z i).1 := by
      fun_prop
    have hcont : Tendsto (fun x : Pos => Function.update z i (x, (z i).2))
        (𝓝 (z i).1) (𝓝 z) := by
      simpa [Function.update_eq_self] using hcont0.tendsto
    have heq : (fun x : Pos => f (Function.update z i (x, (z i).2))) =ᶠ[𝓝 (z i).1]
        (fun x : Pos => g (Function.update z i (x, (z i).2))) := hfg.comp_tendsto hcont
    unfold gradient
    rw [heq.fderiv_eq]
  have hsliceV : ∀ i : Fin N,
      gradient (fun v : Pos => f (Function.update z i ((z i).1, v))) (z i).2 =
      gradient (fun v : Pos => g (Function.update z i ((z i).1, v))) (z i).2 := by
    intro i
    have hcont0 : ContinuousAt (fun v : Pos => Function.update z i ((z i).1, v)) (z i).2 := by
      fun_prop
    have hcont : Tendsto (fun v : Pos => Function.update z i ((z i).1, v))
        (𝓝 (z i).2) (𝓝 z) := by
      simpa [Function.update_eq_self] using hcont0.tendsto
    have heq : (fun v : Pos => f (Function.update z i ((z i).1, v))) =ᶠ[𝓝 (z i).2]
        (fun v : Pos => g (Function.update z i ((z i).1, v))) := hfg.comp_tendsto hcont
    unfold gradient
    rw [heq.fderiv_eq]
  have hlap : ∀ i : Fin N,
      Laplacian.laplacian (fun v : Pos => f (Function.update z i ((z i).1, v))) (z i).2 =
      Laplacian.laplacian (fun v : Pos => g (Function.update z i ((z i).1, v))) (z i).2 := by
    intro i
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
        (EuclideanSpace.basisFun (Fin 3) ℝ),
      InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
        (EuclideanSpace.basisFun (Fin 3) ℝ)]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hcont0 : ContinuousAt (fun v : Pos => Function.update z i ((z i).1, v)) (z i).2 := by
      fun_prop
    have hcont : Tendsto (fun v : Pos => Function.update z i ((z i).1, v))
        (𝓝 (z i).2) (𝓝 z) := by
      simpa [Function.update_eq_self] using hcont0.tendsto
    have heq : (fun v : Pos => f (Function.update z i ((z i).1, v))) =ᶠ[𝓝 (z i).2]
        (fun v : Pos => g (Function.update z i ((z i).1, v))) := hfg.comp_tendsto hcont
    have hiter := (heq.iteratedFDeriv ℝ 2).self_of_nhds
    rw [hiter]
  unfold VPFPChaos.Dynkin.genK
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hsliceX i, hsliceV i, hlap i]

/-- A locally `C²` function admits a globally `C²` cutoff extension agreeing with it
near the base point. -/
lemma trkX2_contDiffAt_extend {N : ℕ} {f : Config N → ℝ} {z0 : Config N}
    (hf : ContDiffAt ℝ 2 f z0) :
    ∃ ψ : Config N → ℝ, ContDiff ℝ 2 ψ ∧ ψ =ᶠ[𝓝 z0] f := by
  obtain ⟨r, hrpos, hrsub⟩ := Metric.eventually_nhds_iff.mp (hf.eventually (by norm_num))
  let χ : ContDiffBump z0 := ⟨r / 4, r / 2, by positivity, by linarith⟩
  refine ⟨fun z => χ z * f z, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ tsupport χ
    · have hmem : z ∈ closedBall z0 (r / 2) := by
        rw [← χ.tsupport_eq]
        exact hz
      have hdist : dist z z0 < r := lt_of_le_of_lt (mem_closedBall.mp hmem) (by linarith)
      have hfz : ContDiffAt ℝ 2 f z := hrsub hdist
      exact (χ.contDiff.contDiffAt).mul hfz
    · have hχ0 : χ =ᶠ[𝓝 z] 0 := by
        have hclosed : IsClosed (tsupport χ) := isClosed_tsupport χ
        have hopen : IsOpen (tsupport χ)ᶜ := hclosed.isOpen_compl
        filter_upwards [hopen.mem_nhds hz] with y hy
        have hy0 : χ y = 0 := by
          by_contra hne
          exact hy (subset_tsupport χ hne)
        exact hy0
      have hprod0 : (fun y => χ y * f y) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
        filter_upwards [hχ0] with y hy
        simp [hy]
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hprod0
  · filter_upwards [χ.eventuallyEq_one] with z hz
    simp [hz]

/-- Continuity of `z ↦ genK σ f z (forceC N z)` at a point where `f` is `C²`
and the force field is continuous. -/
lemma trkX2_genK_continuousAt_of_contDiffAt {N : ℕ} {f : Config N → ℝ} {z0 : Config N}
    {σ : ℝ} (hf : ContDiffAt ℝ 2 f z0) (hforce : ContinuousAt (forceC N) z0) :
    ContinuousAt (fun z => VPFPChaos.Dynkin.genK σ f z (forceC N z)) z0 := by
  obtain ⟨ψ, hψ, hψeq⟩ := trkX2_contDiffAt_extend hf
  have hcontψ : ContinuousAt (fun z => VPFPChaos.Dynkin.genK σ ψ z (forceC N z)) z0 := by
    have hpair : ContinuousAt (fun z : Config N => (z, forceC N z)) z0 :=
      (continuousAt_id (x := z0)).prodMk hforce
    have h1 : ContinuousAt (fun q : Config N × (Fin N → Pos) =>
        VPFPChaos.Dynkin.genK σ ψ q.1 q.2) (z0, forceC N z0) :=
      (VPFPChaos.Dynkin.continuous_genK hψ σ).continuousAt
    exact h1.comp (f := fun z : Config N => (z, forceC N z)) (x := z0) hpair
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hψeq
  have heqf : (fun z => VPFPChaos.Dynkin.genK σ f z (forceC N z)) =ᶠ[𝓝 z0]
      (fun z => VPFPChaos.Dynkin.genK σ ψ z (forceC N z)) := by
    filter_upwards [Metric.ball_mem_nhds z0 hε] with z hz
    have hloc : ψ =ᶠ[𝓝 z] f := Filter.eventually_of_mem
      (Metric.isOpen_ball.mem_nhds hz) (fun y hy => hball hy)
    exact (trkX2_genK_congr_nhds hloc σ (forceC N z)).symm
  exact hcontψ.congr_of_eventuallyEq heqf

/-- The Coulomb force field `forceC N` is continuous at every collision-free
configuration. -/
lemma trkX2_forceC_continuousAt {N : ℕ} {z0 : Config N}
    (hno : ∀ i j : Fin N, i ≠ j → (z0 i).1 ≠ (z0 j).1) :
    ContinuousAt (forceC N) z0 := by
  rw [continuousAt_pi]
  intro i
  have hfun : (fun z : Config N => forceC N z i) = fun z : Config N =>
      (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i,
        (‖(z i).1 - (z j).1‖ ^ 3)⁻¹ • ((z i).1 - (z j).1) := by
    funext z
    rfl
  rw [hfun]
  have hsum : ContDiffAt ℝ 2 (fun z : Config N =>
      ∑ j ∈ Finset.univ.erase i,
        (‖(z i).1 - (z j).1‖ ^ 3)⁻¹ • ((z i).1 - (z j).1)) z0 := by
    apply ContDiffAt.sum
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hne : (z0 i).1 - (z0 j).1 ≠ 0 := sub_ne_zero.mpr (hno i j (Ne.symm hji))
    have hnorm : ContDiffAt ℝ 2 (fun z : Config N => ‖(z i).1 - (z j).1‖) z0 := by
      have hsub : ContDiffAt ℝ 2 (fun z : Config N => (z i).1 - (z j).1) z0 := by fun_prop
      exact hsub.norm ℝ hne
    have h3 : ContDiffAt ℝ 2 (fun z : Config N => ‖(z i).1 - (z j).1‖ ^ 3) z0 :=
      hnorm.pow 3
    have h3ne : ‖(z0 i).1 - (z0 j).1‖ ^ 3 ≠ 0 :=
      pow_ne_zero _ (norm_ne_zero_iff.mpr hne)
    have hinv : ContDiffAt ℝ 2 (fun z : Config N => (‖(z i).1 - (z j).1‖ ^ 3)⁻¹) z0 :=
      h3.inv h3ne
    have hsub : ContDiffAt ℝ 2 (fun z : Config N => (z i).1 - (z j).1) z0 := by fun_prop
    have hsm0 : ContDiffAt ℝ 2 ((fun z : Config N =>
        (‖(z i).1 - (z j).1‖ ^ 3)⁻¹) • fun z : Config N => (z i).1 - (z j).1) z0 :=
      hinv.smul hsub
    have hfun2 : ((fun z : Config N => (‖(z i).1 - (z j).1‖ ^ 3)⁻¹) •
        fun z : Config N => (z i).1 - (z j).1) =
        fun z : Config N => (‖(z i).1 - (z j).1‖ ^ 3)⁻¹ • ((z i).1 - (z j).1) := by
      funext z
      rfl
    rwa [hfun2] at hsm0
  exact hsum.continuousAt.const_smul (N : ℝ)⁻¹

/-- Smoothness of a single pairwise inverse-distance term away from collisions. -/
lemma trkX2_invnorm_contDiffAt {N : ℕ} {i j : Fin N} {z0 : Config N}
    (hne : (z0 i).1 - (z0 j).1 ≠ 0) :
    ContDiffAt ℝ 2 (fun z : Config N => (‖(z i).1 - (z j).1‖)⁻¹) z0 := by
  have hsub : ContDiffAt ℝ 2 (fun z : Config N => (z i).1 - (z j).1) z0 := by fun_prop
  have hnorm : ContDiffAt ℝ 2 (fun z : Config N => ‖(z i).1 - (z j).1‖) z0 :=
    hsub.norm ℝ hne
  exact hnorm.inv (norm_ne_zero_iff.mpr hne)

/-- Local `C²` regularity of the component Hamiltonian `H_J` away from collisions. -/
lemma trkX2_H_contDiffAt {N : ℕ} (J : Finset (Fin N)) {z0 : Config N}
    (hno : ∀ i j : Fin N, i ≠ j → (z0 i).1 ≠ (z0 j).1) :
    ContDiffAt ℝ 2 (fun z : Config N => trkX2_H N J z) z0 := by
  unfold trkX2_H
  have hkin : ContDiffAt ℝ 2 (fun z : Config N => ∑ i ∈ J, ‖(z i).2‖ ^ 2) z0 := by
    apply ContDiffAt.sum
    intro i _
    have hproj : ContDiffAt ℝ 2 (fun z : Config N => (z i).2) z0 := by fun_prop
    exact (contDiff_norm_sq ℝ).contDiffAt.comp z0 hproj
  have hpot : ContDiffAt ℝ 2 (fun z : Config N =>
      ∑ i ∈ J, ∑ j ∈ J.filter (fun j => i < j), (‖(z i).1 - (z j).1‖)⁻¹) z0 := by
    apply ContDiffAt.sum
    intro i _
    apply ContDiffAt.sum
    intro j hj
    have hij : i < j := (Finset.mem_filter.mp hj).2
    have hne : (z0 i).1 - (z0 j).1 ≠ 0 := sub_ne_zero.mpr (hno i j (ne_of_lt hij))
    exact trkX2_invnorm_contDiffAt hne
  exact (contDiffAt_const.add hkin).add (contDiffAt_const.mul hpot)

/-- Local `C²` regularity of the total energy `trkX2_energyR` away from collisions. -/
lemma trkX2_energyR_contDiffAt {N : ℕ} {z0 : Config N}
    (hno : ∀ i j : Fin N, i ≠ j → (z0 i).1 ≠ (z0 j).1) :
    ContDiffAt ℝ 2 (fun z : Config N => trkX2_energyR N z) z0 := by
  unfold trkX2_energyR
  have hkin : ContDiffAt ℝ 2 (fun z : Config N => ∑ i : Fin N, ‖(z i).2‖ ^ 2) z0 := by
    apply ContDiffAt.sum
    intro i _
    have hproj : ContDiffAt ℝ 2 (fun z : Config N => (z i).2) z0 := by fun_prop
    exact (contDiff_norm_sq ℝ).contDiffAt.comp z0 hproj
  have hpot : ContDiffAt ℝ 2 (fun z : Config N =>
      ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
        (‖(z i).1 - (z j).1‖)⁻¹) z0 := by
    apply ContDiffAt.sum
    intro i _
    apply ContDiffAt.sum
    intro j hj
    have hij : i < j := (Finset.mem_filter.mp hj).2
    have hne : (z0 i).1 - (z0 j).1 ≠ 0 := sub_ne_zero.mpr (hno i j (ne_of_lt hij))
    exact trkX2_invnorm_contDiffAt hne
  exact (contDiffAt_const.mul hkin).add (contDiffAt_const.mul hpot)

/-- Local `C²` regularity of `sqrt(H_J)` away from collisions. -/
lemma trkX2_sqrt_H_contDiffAt {N : ℕ} (J : Finset (Fin N)) {z0 : Config N}
    (hno : ∀ i j : Fin N, i ≠ j → (z0 i).1 ≠ (z0 j).1) :
    ContDiffAt ℝ 2 (fun z : Config N => Real.sqrt (trkX2_H N J z)) z0 := by
  have hH := trkX2_H_contDiffAt J hno
  exact hH.sqrt (ne_of_gt (lt_of_lt_of_le zero_lt_one (trkX2_one_le_H N J z0)))

/-- Local `C²` regularity of `sqrt(1 + E)` away from collisions. -/
lemma trkX2_sqrt_energy_contDiffAt {N : ℕ} {z0 : Config N}
    (hno : ∀ i j : Fin N, i ≠ j → (z0 i).1 ≠ (z0 j).1) :
    ContDiffAt ℝ 2 (fun z : Config N => Real.sqrt (1 + trkX2_energyR N z)) z0 := by
  have hE := trkX2_energyR_contDiffAt hno
  have hpos : 1 + trkX2_energyR N z0 ≠ 0 := by
    have hnn : 0 ≤ trkX2_energyR N z0 := trkX2_energyR_nonneg N z0
    linarith
  exact (contDiffAt_const.add hE).sqrt hpos

/-- A path `Z` staying in the no-collision region with `f` locally `C²` along the path
has continuous `trkX2_mart` functional on `[0,T]`. -/
lemma trkX2_mart_continuousOn_of_contDiffAt {N : ℕ} {ν T : ℝ}
    {Z : ℝ → Config N} {f : Config N → ℝ}
    (hZ : ContinuousOn Z (Icc (0 : ℝ) T))
    (hf : ∀ t ∈ Icc (0 : ℝ) T, ContDiffAt ℝ 2 f (Z t))
    (hno : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j : Fin N, i ≠ j → (Z t i).1 ≠ (Z t j).1) :
    ContinuousOn (fun t => trkX2_mart ν f Z t) (Icc (0 : ℝ) T) := by
  have hgen : ContinuousOn (fun s => VPFPChaos.Dynkin.genK ν f (Z s) (forceC N (Z s)))
      (Icc (0 : ℝ) T) := by
    intro t ht
    have hg : ContinuousAt (fun z => VPFPChaos.Dynkin.genK ν f z (forceC N z)) (Z t) :=
      trkX2_genK_continuousAt_of_contDiffAt (hf t ht)
        (trkX2_forceC_continuousAt (hno t ht))
    exact hg.comp_continuousWithinAt (hZ t ht)
  have hint : IntegrableOn (fun s => VPFPChaos.Dynkin.genK ν f (Z s) (forceC N (Z s)))
      (Icc (0 : ℝ) T) volume := hgen.integrableOn_Icc
  have hprim : ContinuousOn (fun t => ∫ s in (0 : ℝ)..t,
      VPFPChaos.Dynkin.genK ν f (Z s) (forceC N (Z s))) (Icc (0 : ℝ) T) := by
    refine (intervalIntegral.continuousOn_primitive hint).congr fun t ht => ?_
    simpa using (intervalIntegral.integral_of_le (μ := volume)
      (f := fun s => VPFPChaos.Dynkin.genK ν f (Z s) (forceC N (Z s))) ht.1)
  have hfZ : ContinuousOn (fun t => f (Z t)) (Icc (0 : ℝ) T) := by
    intro t ht
    exact (hf t ht).continuousAt.comp_continuousWithinAt (hZ t ht)
  exact (hfZ.sub continuousOn_const).sub hprim

/-- Continuity of the component `sqrt(H_J)` martingale functional along a solution path. -/
theorem trkX2_isSol_mart_continuous_H {N : ℕ} {ν T : ℝ} {z0 : Config N} {w : Noise N}
    {Z : ℝ → Config N} (hSol : IsSol ν T z0 w Z) (J : Finset (Fin N)) :
    ContinuousOn (fun t => trkX2_mart ν
      (fun z : Config N => Real.sqrt (trkX2_H N J z)) Z t) (Icc (0 : ℝ) T) := by
  refine trkX2_mart_continuousOn_of_contDiffAt hSol.continuousOn ?_ ?_
  · intro t ht
    exact trkX2_sqrt_H_contDiffAt J (fun i j hij => hSol.noCollision t ht i j hij)
  · intro t ht i j hij
    exact hSol.noCollision t ht i j hij

/-- Continuity of the total-energy `sqrt(1 + E)` martingale functional along a
solution path. -/
theorem trkX2_isSol_mart_continuous_E {N : ℕ} {ν T : ℝ} {z0 : Config N} {w : Noise N}
    {Z : ℝ → Config N} (hSol : IsSol ν T z0 w Z) :
    ContinuousOn (fun t => trkX2_mart ν
      (fun z : Config N => Real.sqrt (1 + trkX2_energyR N z)) Z t) (Icc (0 : ℝ) T) := by
  refine trkX2_mart_continuousOn_of_contDiffAt hSol.continuousOn ?_ ?_
  · intro t ht
    exact trkX2_sqrt_energy_contDiffAt
      (fun i j hij => hSol.noCollision t ht i j hij)
  · intro t ht i j hij
    exact hSol.noCollision t ht i j hij

/-- Almost-everywhere continuity of the component `sqrt(H_J)` martingales under
`sampleLaw`. -/
theorem trkX2_solves_martHJ_continuousOn_ae {N : ℕ} {T ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {Z : Config N × Noise N → ℝ → Config N}
    (hSol : Solves T ν fIn W Z) (c : ℝ) :
    ∀ᵐ ω ∂(sampleLaw N fIn W), ∀ i : Fin N,
      ContinuousOn (fun t => trkX2_martHJRandFunc ν (trkX2_R c N) Z i t ω)
        (Icc (0 : ℝ) T) := by
  filter_upwards [hSol] with ω hω i
  exact trkX2_isSol_mart_continuous_H hω
    (trkX2_component (trkX2_R c N) (trkX2_initX ω) i)

/-- Almost-everywhere continuity of the total-energy `sqrt(1 + E)` martingale
under `sampleLaw`. -/
theorem trkX2_solves_martE_continuousOn_ae {N : ℕ} {T ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {Z : Config N × Noise N → ℝ → Config N}
    (hSol : Solves T ν fIn W Z) :
    ∀ᵐ ω ∂(sampleLaw N fIn W),
      ContinuousOn (fun t => trkX2_martFunc ν
        (fun z : Config N => Real.sqrt (1 + trkX2_energyR N z)) Z t ω)
        (Icc (0 : ℝ) T) := by
  filter_upwards [hSol] with ω hω
  exact trkX2_isSol_mart_continuous_E hω

end VPFPChaos.Tracking.X2
