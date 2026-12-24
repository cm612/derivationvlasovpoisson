module

public import RepulsiveChaos.Infra.Convex.AtomicLaw
public import RepulsiveChaos.Infra.Convex.NormalizedCompact
public import RepulsiveChaos.Infra.Convex.SlopeLimit
import Mathlib.MeasureTheory.Measure.Continuity

/-! Pass the finite-site mass allocation to a continuous distribution.
A finite-range measurable quantization of the identity is sufficient;
pointwise convergence gives the required lower bound for the mass of
each open ball, with no boundary-mass assumption. -/

@[expose] public section

namespace RepulsiveChaos.ConvexProof

open Set Filter MeasureTheory
open scoped ENNReal Topology

private theorem mass_bound_of_eventual_mem {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (A : Set X) (E : ℕ → Set X) (hE : ∀ n, MeasurableSet (E n))
    (hA : ∀ x ∈ A, ∀ᶠ n in atTop, x ∈ E n) {C B : ℝ≥0∞}
    (hB : ∀ᶠ n in atTop, μ (E n) * C ≤ B) : μ A * C ≤ B := by
  obtain ⟨n0,hn0⟩ := eventually_atTop.1 hB
  let U (n : ℕ) : Set X := ⋂ k : {k : ℕ // n+n0 ≤ k}, E k
  have hUm : ∀ n, MeasurableSet (U n) := fun n => MeasurableSet.iInter fun k => hE k
  have hmono : Monotone U := by
    intro n m hnm x hx
    exact mem_iInter.2 fun k => mem_iInter.1 hx ⟨k, (Nat.add_le_add_right hnm _).trans k.2⟩
  have hs : A ⊆ ⋃ n, U n := by
    intro x hx
    obtain ⟨n,hn⟩ := eventually_atTop.1 (hA x hx)
    exact mem_iUnion.2 ⟨n,mem_iInter.2 fun k =>
      hn k ((Nat.le_add_right _ _).trans k.2)⟩
  refine (mul_le_mul_of_nonneg_right (measure_mono hs) zero_le).trans ?_
  rw [hmono.measure_iUnion, ENNReal.iSup_mul]
  exact iSup_le fun n => (mul_le_mul_of_nonneg_right (measure_mono
    (iInter_subset _ (⟨n+n0,le_rfl⟩ : {k : ℕ // n+n0 ≤ k}))) zero_le).trans
      (hn0 (n+n0) (by omega))

private theorem slope_tube_bound {d : ℕ} {φn : ℕ → Space d → ℝ} {φ : Space d → ℝ}
    (hn : ∀ k, ConvexLip (φn k)) (hφ : ConvexLip φ)
    (hlim : ∀ R, TendstoUniformlyOn φn φ atTop (Metric.closedBall 0 R))
    (x : Space d) (r : ℝ) (hr : 0 < r)
    (μ : Measure (Space d)) (T : ℕ → SimpleFunc (Space d) (Space d))
    (hT : ∀ y, Tendsto (fun n => T n y) atTop (𝓝 y))
    (hMass : ∀ n, μ (T n ⁻¹' Metric.closedBall x r) * volume (Metric.closedBall (0 : Space d) 1) ≤
      volume (slopeImage (φn n) (Metric.closedBall x r))) :
    μ (Metric.ball x r) * volume (Metric.closedBall (0 : Space d) 1) ≤
      volume (slopeImage φ (Metric.closedBall x r)) := by
  let S := Metric.closedBall x r
  let K := slopeImage φ S
  have hK : IsCompact K := slopeImage_compact hφ (isCompact_closedBall _ _)
  have hKne : K.Nonempty := by
    obtain ⟨ξ,hξ⟩ := (supportSlopes_compact hφ x).1
    exact ⟨ξ,mem_iUnion.2 ⟨x,mem_iUnion.2 ⟨Metric.mem_closedBall_self hr.le,hξ⟩⟩⟩
  have hKb : K ⊆ Metric.closedBall 0 1 := by
    intro ζ hζ
    obtain ⟨y,hy⟩ := mem_iUnion.1 hζ
    obtain ⟨_,hζ'⟩ := mem_iUnion.1 hy
    exact supportSlopes_subset_ball hφ y hζ'
  let e (n : ℕ) : ℝ := 1 / ((n : ℝ)+1)
  have he (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  have hem : Antitone e := by intro n m h; dsimp [e]; gcongr
  have hel : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let U (n : ℕ) : Set (Space d) := {y | Metric.infDist y K ≤ e n}
  have hUm (n : ℕ) : MeasurableSet (U n) :=
    measurableSet_le (Metric.continuous_infDist_pt K).measurable measurable_const
  have hUa : Antitone U := fun n m h y hy => (show Metric.infDist y K ≤ e m from hy).trans (hem h)
  have hU0 : U 0 ⊆ Metric.closedBall 0 2 := by
    intro y hy
    obtain ⟨z,hz,hd⟩ := hK.isClosed.exists_infDist_eq_dist hKne y
    have hr' : dist y z ≤ 1 := by rw [← hd]; simpa [U,e] using hy
    have hz' : dist z 0 ≤ 1 := hKb hz
    change dist y 0 ≤ 2
    exact (dist_triangle y z 0).trans (by linarith)
  have hUfin : volume (U 0) ≠ ⊤ :=
    ((measure_mono hU0).trans_lt measure_closedBall_lt_top).ne
  have hInter : (⋂ n, U n) = K := by
    ext y
    constructor
    · intro hy
      have hz : Metric.infDist y K = 0 := le_antisymm
        (ge_of_tendsto hel (Eventually.of_forall fun n => show Metric.infDist y K ≤ e n from mem_iInter.1 hy n)) Metric.infDist_nonneg
      exact (hK.isClosed.mem_iff_infDist_zero hKne).2 hz
    · intro hy
      exact mem_iInter.2 fun n => by
        change Metric.infDist y K ≤ e n
        rw [Metric.infDist_zero_of_mem hy]
        exact (he n).le
  change _ ≤ volume K
  rw [← hInter, hUa.measure_iInter (fun n => (hUm n).nullMeasurableSet) ⟨0,hUfin⟩]
  apply le_iInf
  intro m
  refine mass_bound_of_eventual_mem μ (Metric.ball x r) (fun n => T n ⁻¹' S)
    (fun n => (T n).measurable measurableSet_closedBall) ?_ ?_
  · intro y hy
    have hnear : ∀ᶠ n in atTop, T n y ∈ Metric.ball x r :=
      (hT y).eventually (Metric.isOpen_ball.mem_nhds hy)
    exact hnear.mono (fun n hn => show T n y ∈ S from Metric.ball_subset_closedBall hn)
  · filter_upwards [slopeImage_limit φn φ hn hφ hlim S (isCompact_closedBall _ _) (e m) (he m)]
      with n hn'
    refine (hMass n).trans (measure_mono fun y hy => ?_)
    obtain ⟨z,hz,h⟩ := hn' y hy
    exact (Metric.infDist_le_dist_of_mem hz).trans (by simpa [dist_eq_norm] using h)

/-- X2 probability version; the simple-function approximation works even
without a compact-support assumption on the probability. -/
theorem probability_support_volume {d : ℕ} (hd : 1 ≤ d) (μ : Measure (Space d))
    [IsProbabilityMeasure μ] :
    ∃ φ : Space d → ℝ, ConvexLip φ ∧ ∀ x r, 0 < r →
      volume (Metric.closedBall (0 : Space d) 1) * μ (Metric.ball x r) ≤
      volume (slopeImage φ (Metric.closedBall x r)) := by
  let T (n : ℕ) := SimpleFunc.approxOn (id : Space d → Space d) measurable_id univ 0 (mem_univ _) n
  have hT (y : Space d) : Tendsto (fun n => T n y) atTop (𝓝 y) :=
    SimpleFunc.tendsto_approxOn measurable_id (mem_univ _) (by simp)
  choose φn hφn hn0 hMass using fun n => simpleLaw_support hd μ (T n)
  obtain ⟨φ,hφ,hφ0,l,hl,hlim⟩ := normalized_subsequence φn hφn hn0
  refine ⟨φ,hφ,fun x r hr => ?_⟩
  rw [mul_comm]
  exact slope_tube_bound (fun k => hφn (l k)) hφ hlim x r hr μ (T ∘ l)
    (fun y => (hT y).comp hl.tendsto_atTop)
    (fun n => hMass (l n) _ measurableSet_closedBall)

/-- X2 density version, with the exact blueprint normalization and no assumption
on the derivative of the potential. -/
theorem density_support_volume {d : ℕ} (hd : 1 ≤ d) (g : Space d → ℝ)
    (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hgi : Integrable g volume)
    (hgb : ∃ B : ℝ, ∀ x, g x ≤ B) (hgc : HasCompactSupport g)
    (hm : 0 < ∫ x, g x) :
    ∃ φ : Space d → ℝ, ConvexLip φ ∧ ∀ x r, 0 < r →
      volume (Metric.closedBall (0 : Space d) 1) *
        ENNReal.ofReal ((∫ y in Metric.ball x r, g y) / (∫ y, g y)) ≤
      volume (slopeImage φ (Metric.closedBall x r)) := by
  let m := ∫ y, g y
  let ν := (volume : Measure (Space d)).withDensity (fun y => ENNReal.ofReal (g y/m))
  have hm' : 0 < m := hm
  have hν (S : Set (Space d)) (hS : MeasurableSet S) :
      ν S = ENNReal.ofReal ((∫ y in S, g y)/m) := by
    rw [show ν S = ∫⁻ y in S, ENNReal.ofReal (g y/m) from withDensity_apply _ hS,
      ← ofReal_integral_eq_lintegral_ofReal (hgi.integrableOn.div_const _)
        (Eventually.of_forall (fun y => div_nonneg (hg0 y) hm'.le)), integral_div]
  haveI : IsProbabilityMeasure ν := ⟨by rw [hν _ MeasurableSet.univ, Measure.restrict_univ]; simp [m,hm.ne']⟩
  obtain ⟨φ,hφ,h⟩ := probability_support_volume hd ν
  exact ⟨φ,hφ,fun x r hr => by simpa only [hν _ measurableSet_ball,m] using h x r hr⟩

end RepulsiveChaos.ConvexProof
