module

public import VPFPChaos.Infra.Dynkin.Space
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Function.Floor
public import VPFPChaos.Infra.Girsanov.Freeze

/-!
# Progressive measurability

Blueprint `harness/blueprint/GIRSANOV.md`, G2: a process `f : ℝ≥0 → Samp → E` is progressive for
the filtration `filt` (`IsProg f`) when its restriction to `[0,t] × Samp` is measurable for the
product of the Borel σ-algebra of `[0,t]` and `filt t`.

The general lemma `measurable_of_rc` shows that a process which is adapted and right-continuous
in time is progressive: it is the pointwise limit of the approximations `g(ψ_k(u), x)` with
`ψ_k(u) = min(t, (⌊u 2^k⌋ + 1) / 2^k) ∈ [u, t]`, each of which is measurable (the approximation
takes countably many time values, each `≤ t`).

Main declarations: `IsProg`, `measurable_of_rc`, `isProg_of_continuous_adapted`,
`isProg_indicator_lt`, `isProg_comp`.
-/

@[expose] public section

namespace VPFPChaos.Girsanov

open CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open VPFPChaos.Dynkin

section general

variable {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- An adapted, right-continuous-in-time process is jointly measurable on `[0,t] × X` for the
σ-algebra `𝓕 t` (a monotone family). -/
theorem measurable_of_rc {𝓕 : ℝ≥0 → MeasurableSpace X}
    (hmono : ∀ {s t : ℝ≥0}, s ≤ t → 𝓕 s ≤ 𝓕 t) {g : ℝ≥0 → X → E}
    (hrc : ∀ (x : X) (s : ℝ≥0), ContinuousWithinAt (fun u => g u x) (Ici s) s)
    (ha : ∀ t, Measurable[𝓕 t] (g t)) (t : ℝ≥0) :
    Measurable[(inferInstance : MeasurableSpace (Set.Iic t)).prod (𝓕 t)]
      (fun q : Set.Iic t × X => g q.1 q.2) := by
  let _inst : MeasurableSpace X := 𝓕 t
  -- the grid approximation from the right, with values in `[s, t]`
  let ψ : ℕ → ℝ≥0 → ℝ≥0 := fun k s => min t (((⌊s * 2 ^ k⌋₊ + 1 : ℕ) : ℝ≥0) / 2 ^ k)
  let Γ : ℕ → ℕ → X → E := fun k m x => g (min t (((m + 1 : ℕ) : ℝ≥0) / 2 ^ k)) x
  have hΓ : ∀ k m, Measurable (Γ k m) := fun k m => by
    have h1 : Measurable[𝓕 (min t (((m + 1 : ℕ) : ℝ≥0) / 2 ^ k))]
        (g (min t (((m + 1 : ℕ) : ℝ≥0) / 2 ^ k))) := ha _
    exact h1.mono (hmono (min_le_left _ _)) le_rfl
  have hG : ∀ k, Measurable (fun q : Set.Iic t × X => g (ψ k q.1) q.2) := by
    intro k
    have hfl : Measurable (fun q : Set.Iic t × X => ⌊((q.1 : ℝ≥0)) * 2 ^ k⌋₊) :=
      Nat.measurable_floor.comp ((measurable_subtypeVal.comp measurable_fst).mul_const _)
    have hpair : Measurable (fun q : Set.Iic t × X => (q.2, ⌊((q.1 : ℝ≥0)) * 2 ^ k⌋₊)) :=
      measurable_snd.prodMk hfl
    have hΓm : Measurable (fun z : X × ℕ => Γ k z.2 z.1) :=
      measurable_from_prod_countable_left (fun m => hΓ k m)
    have hcomp : (fun q : Set.Iic t × X => g (ψ k q.1) q.2)
        = (fun z : X × ℕ => Γ k z.2 z.1) ∘ (fun q : Set.Iic t × X =>
            (q.2, ⌊((q.1 : ℝ≥0)) * 2 ^ k⌋₊)) := by
      funext q
      rfl
    rw [hcomp]
    exact hΓm.comp hpair
  -- pointwise convergence of the approximations
  have hψ : ∀ (k : ℕ) (s : ℝ≥0), s ≤ t → s ≤ ψ k s := by
    intro k s hst
    refine le_min hst ?_
    rw [le_div_iff₀ (pow_pos two_pos k)]
    have := Nat.lt_floor_add_one (s * 2 ^ k)
    push_cast
    exact this.le
  have hψup : ∀ (k : ℕ) (s : ℝ≥0), ψ k s ≤ s + (1 / 2) ^ k := by
    intro k s
    refine min_le_of_right_le ?_
    have hpos : (0 : ℝ≥0) < 2 ^ k := pow_pos two_pos k
    have hm : ((⌊s * 2 ^ k⌋₊ : ℕ) : ℝ≥0) ≤ s * 2 ^ k := Nat.floor_le (by positivity)
    have hone : (1 / 2 : ℝ≥0) ^ k * 2 ^ k = 1 := by
      rw [← mul_pow]
      norm_num
    rw [div_le_iff₀ hpos, add_mul, hone]
    push_cast
    exact add_le_add hm le_rfl
  have hlim : ∀ q : Set.Iic t × X, Tendsto (fun k => g (ψ k q.1) q.2) atTop
      (𝓝 (g q.1 q.2)) := by
    intro q
    set s : ℝ≥0 := (q.1 : ℝ≥0) with hs_def
    have hst : s ≤ t := q.1.2
    have hup : Tendsto (fun k : ℕ => s + (1 / 2 : ℝ≥0) ^ k) atTop (𝓝 s) := by
      have h0 : Tendsto (fun k : ℕ => (1 / 2 : ℝ≥0) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
      simpa using (tendsto_const_nhds (x := s)).add h0
    have hψs : Tendsto (fun k => ψ k s) atTop (𝓝[Ici s] s) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall fun k => ?_)
      · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
          (fun k => hψ k s hst) (fun k => hψup k s)
      · exact hψ k s hst
    exact (hrc q.2 s).tendsto.comp hψs
  exact measurable_of_tendsto_metrizable (fun k => hG k)
    (tendsto_pi_nhds.2 fun q => hlim q)

/-- Progressive measurability for a filtration `𝓕` on `X`. -/
def IsProg' (𝓕 : ℝ≥0 → MeasurableSpace X) (f : ℝ≥0 → X → E) : Prop :=
  ∀ t : ℝ≥0, Measurable[(inferInstance : MeasurableSpace (Set.Iic t)).prod (𝓕 t)]
    (fun q : Set.Iic t × X => f q.1 q.2)

end general

section prog

variable {U : Type*} [MeasurableSpace U] {N : ℕ} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Progressive measurability for the filtration `filt`. -/
def IsProg (f : ℝ≥0 → Samp U N → E) : Prop :=
  ∀ t : ℝ≥0, Measurable[(inferInstance : MeasurableSpace (Set.Iic t)).prod (filt t)]
    (fun q : Set.Iic t × Samp U N => f q.1 q.2)

/-- A continuous adapted process is progressive. -/
theorem isProg_of_continuous_adapted (f : ℝ≥0 → Samp U N → E) (hc : ∀ p, Continuous fun t => f t p)
    (ha : ∀ t, Measurable[filt t] (f t)) : IsProg f := by
  intro t
  exact measurable_of_rc (𝓕 := filt) (fun hst => filt_mono hst) (g := f)
    (fun p s => (hc p).continuousWithinAt) (fun t => ha t) t

/-- Multiplying a progressive process by the indicator of `{u < ζ}` for a stopping time `ζ`
gives a progressive process. -/
theorem isProg_indicator_lt (ζ : Samp U N → ℝ≥0∞) (hζ : IsStopTime ζ) (f : ℝ≥0 → Samp U N → E)
    (hf : IsProg f) : IsProg (fun u p => if (u : ℝ≥0∞) < ζ p then f u p else 0) := by
  have hind : IsProg (fun (u : ℝ≥0) (p : Samp U N) => (if (u : ℝ≥0∞) < ζ p then (1 : ℝ) else 0)) := by
    intro t
    refine measurable_of_rc (𝓕 := filt) (fun hst => filt_mono hst)
      (g := fun (u : ℝ≥0) (p : Samp U N) => (if (u : ℝ≥0∞) < ζ p then (1 : ℝ) else 0))
      ?_ ?_ t
    · intro p s
      show Tendsto (fun u : ℝ≥0 => if (u : ℝ≥0∞) < ζ p then (1 : ℝ) else 0) (𝓝[Ici s] s)
        (𝓝 (if (s : ℝ≥0∞) < ζ p then (1 : ℝ) else 0))
      by_cases h : (s : ℝ≥0∞) < ζ p
      · have hev : ∀ᶠ u : ℝ≥0 in 𝓝 s, (u : ℝ≥0∞) < ζ p :=
          (ENNReal.continuous_coe.tendsto s).eventually (gt_mem_nhds h)
        have hev' : ∀ᶠ u : ℝ≥0 in 𝓝[Ici s] s, (if (u : ℝ≥0∞) < ζ p then (1 : ℝ) else 0) = 1 :=
          (hev.filter_mono nhdsWithin_le_nhds).mono fun u hu => if_pos hu
        rw [if_pos h]
        exact tendsto_const_nhds.congr' (hev'.mono fun u hu => hu.symm)
      · have hev' : ∀ u ∈ Ici s, ¬ ((u : ℝ≥0∞) < ζ p) := fun u hu =>
          not_lt.2 (le_trans (not_lt.1 h) (ENNReal.coe_le_coe.2 hu))
        rw [if_neg h]
        exact tendsto_const_nhds.congr'
          (eventually_nhdsWithin_of_forall fun u hu => (if_neg (hev' u hu)).symm)
    · intro t'
      letI : MeasurableSpace (Samp U N) := filt t'
      refine Measurable.ite ?_ measurable_const measurable_const
      have hset : {a : Samp U N | (t' : ℝ≥0∞) < ζ a} = {p | ζ p ≤ (t' : ℝ≥0∞)}ᶜ := by
        ext a
        simp [not_le]
      show MeasurableSet {a : Samp U N | (t' : ℝ≥0∞) < ζ a}
      rw [hset]
      exact (hζ t').compl
  intro t
  convert (hind t).smul (hf t) using 1
  funext q
  dsimp only [Pi.smul_apply]
  by_cases h : ((q.1 : ℝ≥0) : ℝ≥0∞) < ζ q.2 <;> simp [h]

/-- Composition of a progressive process with a jointly measurable map is progressive. -/
theorem isProg_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
    [BorelSpace F] {f : ℝ≥0 → Samp U N → E} (hf : IsProg f) {g : ℝ≥0 → E → F}
    (hg : Measurable fun q : ℝ≥0 × E => g q.1 q.2) : IsProg (fun u p => g u (f u p)) := by
  intro t
  letI : MeasurableSpace (Samp U N) := filt t
  have hpair : Measurable[(inferInstance : MeasurableSpace (Set.Iic t)).prod (filt t)]
      (fun q : Set.Iic t × Samp U N => ((q.1 : ℝ≥0), f q.1 q.2)) :=
    (measurable_subtypeVal.comp measurable_fst).prodMk (hf t)
  exact hg.comp hpair

/-- Measurability of the previous-window average of a progressive real process: for `m ≥ 1` the
average over `[t_{m-1}, t_m]` is `filt (t_m)`-measurable as a function of the path (Fubini for the
clamped integrand, which is `filt (t_m)`-measurable because the integration domain ends at
`t_m`). -/
theorem measurable_winAvg_filt [CompleteSpace E] [SecondCountableTopology E] (T : ℝ≥0) (n : ℕ)
    {δ : ℝ≥0 → Samp U N → E} (hδ : IsProg δ) (m : ℕ) :
    Measurable[filt (mesh 0 T n m)] (fun p : Samp U N => winAvg T n (fun u : ℝ => δ u.toNNReal p) m) := by
  rcases eq_or_ne m 0 with rfl | hm
  · have hzero : (fun p : Samp U N => winAvg T n (fun u : ℝ => δ u.toNNReal p) 0) = fun _ => 0 := by
      funext p
      simp [winAvg]
    rw [hzero]
    exact measurable_const
  · set b : ℝ≥0 := mesh 0 T n m with hb
    let c : ℝ → ℝ≥0 := fun u => min u.toNNReal b
    have hc : Measurable c := measurable_real_toNNReal.min measurable_const
    let a' : ℝ := ((mesh 0 T n (m - 1) : ℝ≥0) : ℝ)
    let b' : ℝ := (b : ℝ)
    have hab : a' ≤ b' := by
      have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 hm
      have hc' : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (Nat.sub_le m 1)
      show ((mesh 0 T n (m - 1) : ℝ≥0) : ℝ) ≤ ((mesh 0 T n m : ℝ≥0) : ℝ)
      rw [coe_mesh_real, coe_mesh_real]
      exact mul_le_mul_of_nonneg_left hc' (by positivity)
    have ha0 : 0 ≤ a' := NNReal.coe_nonneg _
    letI : MeasurableSpace (Samp U N) := filt b
    have hδb : Measurable[(inferInstance : MeasurableSpace (Set.Iic b)).prod (filt b)]
        (fun q : Set.Iic b × Samp U N => δ q.1 q.2) := hδ b
    -- the clamped integrand on `Samp × ℝ`
    have hcl : Measurable[(filt b).prod (inferInstance : MeasurableSpace ℝ)]
        (fun x : Samp U N × ℝ => (⟨c x.2, min_le_right _ _⟩ : Set.Iic b)) :=
      (hc.comp measurable_snd).subtype_mk
    have hΦ : Measurable[(filt b).prod (inferInstance : MeasurableSpace ℝ)]
        (fun x : Samp U N × ℝ => ((⟨c x.2, min_le_right _ _⟩ : Set.Iic b), x.1)) :=
      hcl.prodMk measurable_fst
    have hF : Measurable[(filt b).prod (inferInstance : MeasurableSpace ℝ)]
        (fun x : Samp U N × ℝ => δ (c x.2) x.1) := hδb.comp hΦ
    let Gp : Samp U N × ℝ → E := (Prod.snd ⁻¹' Set.Ioc a' b').indicator
      (fun x : Samp U N × ℝ => δ (c x.2) x.1)
    have hGp : Measurable[(filt b).prod (inferInstance : MeasurableSpace ℝ)] Gp :=
      hF.indicator (measurableSet_Ioc.preimage measurable_snd)
    have hSM : StronglyMeasurable (fun p : Samp U N => ∫ u, Gp (p, u) ∂volume) :=
      (hGp.stronglyMeasurable).integral_prod_right'
    have key : (fun p : Samp U N => winAvg T n (fun u : ℝ => δ u.toNNReal p) m)
        = fun p : Samp U N => (((T / n : ℝ≥0) : ℝ))⁻¹ • ∫ u, Gp (p, u) ∂volume := by
      funext p
      unfold winAvg
      rw [if_neg hm]
      congr 1
      have hint : ∫ u, Gp (p, u) ∂volume
          = ∫ u in Set.Ioc a' b', δ (c u) p := by
        rw [← integral_indicator measurableSet_Ioc]
        rfl
      rw [hint, intervalIntegral.integral_of_le hab]
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
      have hu0 : 0 ≤ u := le_trans ha0 hu.1.le
      have hcu : c u = u.toNNReal := by
        show min u.toNNReal b = u.toNNReal
        apply min_eq_left
        rw [hb, ← NNReal.coe_le_coe, Real.coe_toNNReal _ hu0]
        exact hu.2
      simp only [hcu]
    rw [key]
    exact hSM.measurable.const_smul ((((T / n : ℝ≥0) : ℝ))⁻¹)

end prog

end VPFPChaos.Girsanov
