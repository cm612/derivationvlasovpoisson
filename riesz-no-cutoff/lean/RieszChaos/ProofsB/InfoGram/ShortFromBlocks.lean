module

public import RieszChaos.ProofsB.InfoGram.ObservationRate
public import RieszChaos.ProofsB.InfoGram.ProductDatum
public import RieszChaos.ProofsB.InfoGram.ShortFromRates

/-! # Corollary short from actual posterior block certificates -/

@[expose] public section
namespace RieszChaos
open Filter Set MeasureTheory
open scoped ENNReal Topology

structure InfoGramShortFamily (M : ℕ) (t : ℕ → ℝ) (R : ℕ → ℝ) (c C cI K : ℝ) where
  CM : ℝ
  L : ℝ
  Cstar : ℝ
  T : ℝ
  hCM : 0≤CM
  hL : 0<L
  hCs : 0<Cstar
  hT : 0<T
  ℓ : ℕ → ℕ
  a : ℕ → ℝ
  ha : ∀ j, 0<a j
  x : (∀ k, ParameterSpace (ℓ k)) → FixedDatumRaw
  s : ℕ → ℕ
  hs : StrictMono s
  htime : ∀ j, t (s j) ∈ fixedTimeInterval T
  hmAffinity : ∀ j choice, Measurable (fun p=>fixedAffinity (s j) choice
    (fixedDatumFlows (x p) (s j)) (fixedDatumProfile (x p)) (t (s j)))
  blocks : ∀ᶠ j in atTop, Nonempty
    (InfoGramObservationBlock ℓ a M (s j) c C cI K CM L Cstar T (t (s j)) (R j) x)

structure InfoGramShortFiniteFamily (M : ℕ) (t : ℕ → ℝ) (r c C cI K : ℝ)
    extends InfoGramShortFamily M t (fun _=>r) c C cI K where
  ok : ∀ p, (∀ j, p j ∈ parameterBox (a j) (ℓ j)) → IsFiniteFixedDatum M T (x p)
  hmTV : ∀ j, AEStronglyMeasurable (fun p=>fixedTVLaw (s j) .pure (x p) (t (s j)))
    (Measure.infinitePi fun k=>uniformParameterMeasure (a k) (ℓ k))

structure InfoGramShortSmoothFamily (t : ℕ → ℝ) (c C cI K : ℝ)
    extends InfoGramShortFamily 6 t (fun j=>((j:ℝ)+1)^2) c C cI K where
  ok : ∀ p, (∀ j, p j ∈ parameterBox (a j) (ℓ j)) → IsSmoothFixedDatum T (x p)
  hm0 : Measurable (fun p=>fixedDatumInitial (x p))
  hmf : Measurable (fun p=>fixedDatumProfile (x p))
  hmS : Measurable (fun p=>fixedDatumFlows (x p))
  hmEvent : ∀ N choice t u, Measurable (fun p=>fixedEventProbability N choice
    (fixedDatumFlows (x p) N) (fixedDatumProfile (x p)) t u)

/-- The frozen short-time alternatives, derived from analytic block
certificates rather than from hypothesised posterior averages. The
smooth certificate has an increasing sparse block schedule. -/
theorem infoGram_short_from_blocks (M : ℕ) (t : ℕ → ℝ) (ht : IsShortTimeNullSequence t)
    (c C cI K : ℝ) (hc : 0<c) (hC : 0<C) (hcI : 0<cI) (hK : 0≤K)
    (lower : ¬ Tendsto (shortScale t) atTop (𝓝 0) →
      ∃ r : ℝ, 0<r ∧ Nonempty (InfoGramShortFiniteFamily M t r c C cI K))
    (upper : ShortScaleUnbounded t → Nonempty (InfoGramShortSmoothFamily t c C cI K)) :
    (ShortTVLimitZero M t → Tendsto (shortScale t) atTop (𝓝 0)) ∧
    (ShortScaleUnbounded t →
      ∃ (T : ℝ) (x : FixedDatumRaw) (s : ℕ → ℕ), 0 < T ∧ IsSmoothFixedDatum T x ∧
        StrictMono s ∧ ∀ choice : FixedQChoice, ShortTVLimitOneAlong t s choice x) := by
  obtain ⟨b,hb,H⟩ := infoGram_observation_posterior_rate c C cI K hc hC hcI hK
  apply infoGram_short_from_rates M t ht
  · intro hNo
    obtain ⟨r,hr,⟨A⟩⟩ := lower hNo
    let U := infoGram_finite_product_datum M A.T A.ℓ A.a A.ha A.x A.ok
    obtain ⟨ρ,hρ,hLim,hmean⟩ := H A.CM A.L A.Cstar A.T A.hCM A.hL A.hCs A.ℓ A.a A.ha M
      A.s A.hs (fun j=>t (A.s j)) (fun _=>r) A.x A.htime A.hmAffinity A.blocks
    have hL := A.hL
    refine ⟨A.T,U,A.s,b*A.L^2*r,ρ,A.hT,A.hs,by positivity,hLim,hρ,A.htime,A.hmTV,
      fun j=>A.hmAffinity j .pure,?_⟩
    exact hmean.mono fun j hj=> hj .pure
  · intro hU
    obtain ⟨A⟩ := upper hU
    let U := infoGram_smooth_product_datum A.T A.ℓ A.a A.ha A.x A.ok A.hm0 A.hmf A.hmS A.hmEvent
    obtain ⟨ρ,hρ,hLim,hmean⟩ := H A.CM A.L A.Cstar A.T A.hCM A.hL A.hCs A.ℓ A.a A.ha 6
      A.s A.hs (fun j=>t (A.s j)) (fun j=>((j:ℝ)+1)^2) A.x A.htime A.hmAffinity A.blocks
    have hsmall := hLim.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))
    obtain ⟨n,hn⟩ := eventually_atTop.mp (hmean.and hsmall)
    let s := fun j=>A.s (n+j)
    have hs : StrictMono s := fun _ _ h => A.hs (Nat.add_lt_add_left h n)
    let B := b*A.L^2
    have hL := A.hL
    have hB : 0<B := by dsimp [B]; positivity
    refine ⟨A.T,U,s,B,A.hT,hs,hB,fun j=>A.htime (n+j),fun j choice=>A.hmAffinity (n+j) choice,?_⟩
    intro j choice
    have ⟨h,hρsmall⟩ := hn (n+j) (by omega)
    refine (h choice).trans (ENNReal.ofReal_le_ofReal ?_)
    have hcomp : (j:ℝ)+1 ≤ ((n+j:ℕ):ℝ)+1 := by
      have h : (j:ℝ) ≤ ((n+j:ℕ):ℝ) := by exact_mod_cast Nat.le_add_left j n
      exact add_le_add h le_rfl
    have hpow := pow_le_pow_left₀ (by positivity : (0:ℝ)≤(j:ℝ)+1) hcomp 2
    have hExp : Real.exp (-(B*(((n+j:ℕ):ℝ)+1)^2)) ≤ Real.exp (-(B*((j:ℝ)+1)^2)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hpow hB.le))
    exact mul_le_mul (by linarith only [show ρ (n+j)<1 from hρsmall]) hExp (Real.exp_pos _).le (by norm_num)

end RieszChaos
