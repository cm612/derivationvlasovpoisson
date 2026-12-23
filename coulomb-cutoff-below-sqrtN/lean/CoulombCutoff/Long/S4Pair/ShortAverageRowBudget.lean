module

public import CoulombCutoff.Long.S4Pair.ShortAverageStoppedTimes
public import CoulombCutoff.Long.S4Pair.ShortAverageFar
public import CoulombCutoff.Long.S4Pair.ShortAverageVisitMean
public import CoulombCutoff.Long.S4Pair.ShortAverageMeasureCore

/-! Simultaneous Bernstein budget for the clipped rows over the dyadic shells. -/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set
open scoped ENNReal

/-- One product-law test controls the clipped far/high row at every shell.
It is only a test on the reference marks. With an enlarged radius, the
same test bounds the contributing pairs in the shifted configurations. -/
theorem shortAvg_all_shell_clip_rows (c : AvgCtx) (μ : Measure Phase) {N K : ℕ}
    (hN : 1 ≤ N) (hφ : Continuous (fun p : ℝ × ℝ × Phase => c.φ p.1 p.2.1 p.2.2))
    {m t M Λ B C a α : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)
    (hM : 0 ≤ M) (hΛ : 0 ≤ Λ) (hB : 0 < B) (hC : 0 ≤ C)
    (ha : 0 ≤ a+α) (hK : (K : ℝ) ≤ Real.exp α) (hMm : m*M ≤ 1)
    [IsProbabilityMeasure μ] (r ρ : ℕ → ℝ)
    (hr : ∀ k ∈ Finset.range K, 0 < r k)
    (hmean : ∀ k ∈ Finset.range K, ∀ z,
      ∫⁻ z', ENNReal.ofReal (visitTimeR c (ρ k) m t z z') ∂μ ≤
      ENNReal.ofReal (C*m*r k^3)) :
    Measure.pi (fun _ : Fin N => μ)
      {Z | ∃ k ∈ Finset.range K, ∃ i : Fin N,
        2*(2*Λ*C*(r k+m^2*M)+(a+α+Real.log N)*B) ≤
          ∑ j ∈ Finset.univ.erase i,
            min (shortAvgClipCoeff N m (r k) M Λ * visitTimeR c (ρ k) m t (Z i) (Z j)) B} ≤
      ENNReal.ofReal (Real.exp (-a)) := by
  let E (k : ℕ) : Set (Config N) := {Z | ∃ i : Fin N,
    2*(2*Λ*C*(r k+m^2*M)+(a+α+Real.log N)*B) ≤
      ∑ j ∈ Finset.univ.erase i,
        min (shortAvgClipCoeff N m (r k) M Λ * visitTimeR c (ρ k) m t (Z i) (Z j)) B}
  refine (measure_mono (t := ⋃ k ∈ Finset.range K, E k) ?_).trans
    (shortAvg_shell_exception_union _ E hK ?_)
  · rintro Z ⟨k,hk,i,hi⟩
    exact mem_iUnion₂.2 ⟨k,hk,i,hi⟩
  · intro k hk
    exact shortAvg_radius_clip_cost_rows c μ hN hφ (hr k hk) hm hm1 hM hΛ hB hC ha hMm
      (hmean k hk)

/-- The enlarged inner-window visit time is jointly measurable in time and
both marks. This is stronger than separate slice measurability. -/
theorem shortAvg_visitTime_joint_measurable (c : AvgCtx)
    (hφ : Continuous (fun p : ℝ × ℝ × Phase => c.φ p.1 p.2.1 p.2.2))
    (ρ m : ℝ) : Measurable fun q : ℝ × Phase × Phase => visitTimeR c ρ m q.1 q.2.1 q.2.2 := by
  let R (p : (ℝ × Phase × Phase) × ℝ) := c.relPos p.1.1 p.2 p.1.2.1 p.1.2.2
  have hc : Continuous R := by
    have h₁ : Continuous (fun p : (ℝ × Phase × Phase) × ℝ =>
        c.φ (p.1.1 + p.2) p.1.1 p.1.2.1) := hφ.comp (by fun_prop :
          Continuous fun p : (ℝ × Phase × Phase) × ℝ =>
            ((p.1.1 + p.2, p.1.1, p.1.2.1) : ℝ × ℝ × Phase))
    have h₂ : Continuous (fun p : (ℝ × Phase × Phase) × ℝ =>
        c.φ (p.1.1 + p.2) p.1.1 p.1.2.2) := hφ.comp (by fun_prop :
          Continuous fun p : (ℝ × Phase × Phase) × ℝ =>
            ((p.1.1 + p.2, p.1.1, p.1.2.2) : ℝ × ℝ × Phase))
    exact h₁.fst.sub h₂.fst
  let S : Set ((ℝ × Phase × Phase) × ℝ) := {p | ‖R p‖ ≤ ρ} ∩ Prod.snd ⁻¹' Ioc 0 m
  have hs : MeasurableSet S := (isClosed_le hc.norm continuous_const).measurableSet.inter
    (measurable_snd measurableSet_Ioc)
  change Measurable fun q : ℝ × Phase × Phase => (volume (Prod.mk q ⁻¹' S)).toReal
  exact (measurable_measure_prodMk_left hs).ennreal_toReal

set_option maxHeartbeats 1200000 in
/-- The original-mark test for clipping failure over any finite shell set is a
Borel space-time event, as required by the stopped-time transfer. -/
theorem shortAvg_clipped_rows_bad_measurable (c : AvgCtx) {N : ℕ}
    (hφ : Continuous (fun p : ℝ × ℝ × Phase => c.φ p.1 p.2.1 p.2.2))
    (K : ℕ) (ρ coeff cap level : ℕ → ℝ) (m : ℝ) :
    MeasurableSet {q : ℝ × Config N | ∃ k ∈ Finset.range K, ∃ i : Fin N,
      level k ≤ ∑ j ∈ Finset.univ.erase i,
        min (coeff k * visitTimeR c (ρ k) m q.1 (q.2 i) (q.2 j)) (cap k)} := by
  classical
  have h (k : ℕ) (i : Fin N) : Measurable fun q : ℝ × Config N =>
      ∑ j ∈ Finset.univ.erase i, min (coeff k * visitTimeR c (ρ k) m q.1 (q.2 i) (q.2 j)) (cap k) := by
    refine Finset.measurable_sum _ fun j _ => Measurable.min ?_ measurable_const
    have hi : Measurable (fun q : ℝ × Config N => q.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    have hj : Measurable (fun q : ℝ × Config N => q.2 j) :=
      (measurable_pi_apply j).comp measurable_snd
    have harg : Measurable (fun q : ℝ × Config N => (q.1, q.2 i, q.2 j)) :=
      measurable_fst.prodMk (hi.prodMk hj)
    have hv0 : Measurable (fun a : ℝ × Phase × Phase => visitTimeR c (ρ k) m a.1 a.2.1 a.2.2) :=
      shortAvg_visitTime_joint_measurable c hφ (ρ k) m
    have hv1 := hv0.comp harg
    have hcoef : Measurable (fun _ : ℝ × Config N => coeff k) := measurable_const
    exact hcoef.mul hv1
  have heq : {q : ℝ × Config N | ∃ k ∈ Finset.range K, ∃ i : Fin N,
      level k ≤ ∑ j ∈ Finset.univ.erase i,
        min (coeff k * visitTimeR c (ρ k) m q.1 (q.2 i) (q.2 j)) (cap k)} =
      ⋃ k ∈ Finset.range K, ⋃ i : Fin N, {q : ℝ × Config N |
        level k ≤ ∑ j ∈ Finset.univ.erase i,
          min (coeff k * visitTimeR c (ρ k) m q.1 (q.2 i) (q.2 j)) (cap k)} := by
    ext q
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨k, hk, i, hki⟩
      exact ⟨k, hk, i, hki⟩
    · rintro ⟨k, hk, i, hki⟩
      exact ⟨k, hk, i, hki⟩
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun k _ => MeasurableSet.iUnion fun i =>
    measurableSet_le measurable_const (h k i)


/-- Transfer the test on original marks directly to actual trajectories.
No velocity-change Jacobian is needed for these enlarged-radius rows. -/
theorem shortAvg_stopped_clipped_rows {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ}
    {n : ℝ} {fin ϕ : Phase → ℝ} {Cg : ℝ} (hP : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {N K : ℕ} {Kε : Pos → Pos} {ob : PairObs}
    (hS : PairSolObs ω T β c C₀ fin f φ N Kε ob) {Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow Kε Φ) (cx : AvgCtx)
    (hφ : Continuous (fun p : ℝ × ℝ × Phase => cx.φ p.1 p.2.1 p.2.2))
    {m M Λ Bcap C A B α : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)
    (hM : 0 ≤ M) (hΛ : 0 ≤ Λ) (hBcap : 0 < Bcap) (hC : 0 ≤ C)
    (hA : 0 ≤ A*pLong β κ N+α) (hK : (K : ℝ) ≤ Real.exp α) (hMm : m*M ≤ 1)
    (r ρ : ℕ → ℝ) (hr : ∀ k ∈ Finset.range K, 0 < r k)
    (hμ : ∀ t ∈ Icc (0 : ℝ) T, IsProbabilityMeasure
      (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t))
    (hmean : ∀ t ∈ Icc (0 : ℝ) T, ∀ k ∈ Finset.range K, ∀ z,
      ∫⁻ z', ENNReal.ofReal (visitTimeR cx (ρ k) m t z z')
        ∂(vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t) ≤
      ENNReal.ofReal (C*m*r k^3)) :
    let p := pLong β κ N
    let a := Real.exp ((B-A)*p/2)
    let E : Set (ℝ × Config N) := {q | ∃ k ∈ Finset.range K, ∃ i : Fin N,
        2*(2*Λ*C*(r k+m^2*M)+(A*p+α+Real.log N)*Bcap) ≤
          ∑ j ∈ Finset.univ.erase i,
            min (shortAvgClipCoeff N m (r k) M Λ * visitTimeR cx (ρ k) m q.1 (q.2 i) (q.2 j)) Bcap}
    initialLaw fin N {Z₀ | ∃ ts ∈ Icc (0 : ℝ) T,
      (∀ t ∈ Icc (0 : ℝ) ts, logRatio Φ (referenceDensity ϕ Cg W fin φ N) fin t Z₀ ≤ B*p) ∧
      ENNReal.ofReal a < volume {t | t ∈ Icc (0 : ℝ) ts ∧ (t,Φ t Z₀) ∈ E}} ≤
      ENNReal.ofReal (T*a) := by
  let p := pLong β κ N
  have hE := shortAvg_clipped_rows_bad_measurable (N := N) cx hφ K ρ
    (fun k => shortAvgClipCoeff N m (r k) M Λ) (fun _ => Bcap)
    (fun k => 2*(2*Λ*C*(r k+m^2*M)+(A*p+α+Real.log N)*Bcap)) m
  apply shortAvg_stopped_times_transfer_of_datum hP hS hΦ hE
  intro t ht
  letI := hμ t ht
  have hN : 1 ≤ N := by have := hS.two_le; omega
  exact shortAvg_all_shell_clip_rows cx _ hN hφ hm hm1 hM hΛ hBcap hC hA hK hMm r ρ hr (hmean t ht)



/-- Enlarge each visit radius by the same fixed factor. The row's
conditional mean bound follows from the transported reference density;
it is not an extra independent hypothesis in the stopped estimate. -/
theorem shortAvg_stopped_clipped_rows_of_datum {ω T β c C₀ κ : ℝ}
    {χ : ℝ → ℝ} {W : Phase → ℝ} {n : ℝ} {fin ϕ : Phase → ℝ} {Cg R : ℝ}
    (hP : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos, ∀ ob : PairObs,
      PairSolObs ω T β c C₀ fin f φ N Kε ob →
      ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
      ∀ (K : ℕ) (m M Λ Bcap A B α : ℝ), 0 < m → m ≤ 1 → 0 ≤ M → 0 ≤ Λ → 0 < Bcap →
      0 ≤ A*pLong β κ N+α → (K : ℝ) ≤ Real.exp α → m*M ≤ 1 →
      ∀ r : ℕ → ℝ, (∀ k ∈ Finset.range K, 0 < r k) →
      let p := pLong β κ N
      let a := Real.exp ((B-A)*p/2)
      let g := referenceDensity ϕ Cg W fin φ N
      let e : PairEnv := ⟨ω, β, κ, χ, f, g, φ, Kε, ob⟩
      let E : Set (ℝ × Config N) := {q | ∃ k ∈ Finset.range K, ∃ i : Fin N,
        2*(2*Λ*C*(r k+m^2*M)+(A*p+α+Real.log N)*Bcap) ≤
          ∑ j ∈ Finset.univ.erase i,
            min (shortAvgClipCoeff N m (r k) M Λ *
              visitTimeR e.sctx (R*r k) m q.1 (q.2 i) (q.2 j)) Bcap}
      initialLaw fin N {Z₀ | ∃ ts ∈ Icc (0 : ℝ) T,
        (∀ t ∈ Icc (0 : ℝ) ts, logRatio Φ g fin t Z₀ ≤ B*p) ∧
        ENNReal.ofReal a < volume {t | t ∈ Icc (0 : ℝ) ts ∧ (t,Φ t Z₀) ∈ E}} ≤
        ENNReal.ofReal (T*a) := by
  obtain ⟨C₀', hC₀', Hmean⟩ := shortAvg_reference_visit_mean hP
  obtain ⟨L, K₀, -, -, Cs, Henv⟩ := capEnv_facts hP
  refine ⟨C₀'*R^3, by positivity, ?_⟩
  intro f φ N Kε ob hS Φ hΦ K m M Λ Bcap A B α hm hm1 hM hΛ hBcap hA hK hmM r hr p a g e E
  have hω : ω = 1 ∨ ω = -1 := by simpa using hP.ω_mem
  have hφc := IsVlasovCharacteristic.continuous hω hS.sol hS.char
  obtain ⟨-, -, -, -, -, hprob, -⟩ := Henv f φ N Kε ob hS
  have hp' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : IsProbabilityMeasure (vlasovMeasure g t) :=
    hprob t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine shortAvg_stopped_clipped_rows hP hS hΦ e.sctx hφc hm hm1 hM hΛ hBcap
    (by positivity : 0 ≤ C₀'*R^3) hA hK hmM r (fun k => R*r k) hr hp' ?_
  intro t ht k hk z
  have H := Hmean f φ N Kε ob hS t ht m hm1 z (R*r k) (mul_nonneg hR (hr k hk).le)
  rw [show C₀'*R^3 * m * r k^3 = C₀' * (R*r k)^3 * m by ring]
  exact H

end CoulombCutoff

