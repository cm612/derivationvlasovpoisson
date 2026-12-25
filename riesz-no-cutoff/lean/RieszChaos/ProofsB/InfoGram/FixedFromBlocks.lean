module

public import RieszChaos.ProofsB.InfoGram.ProductDatum
public import RieszChaos.ProofsB.InfoGram.PosteriorRate
public import RieszChaos.ProofsB.InfoGram.FinitePolynomial
public import RieszChaos.ProofsB.InfoGram.DistributionMean

/-! # Exact fixed-data conclusions from their analytic block inputs -/

@[expose] public section
namespace RieszChaos
open Filter Set MeasureTheory
open scoped ENNReal Topology

private theorem infoGram_log_nat_nonneg (N : ℕ) : 0 ≤ Real.log (N:ℝ) := by
  cases N with
  | zero => simp
  | succ n =>
    exact Real.log_nonneg (by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n)))

structure InfoGramFiniteFamily (M : ℕ) (P b c C cI K : ℝ) where
  CM : ℝ
  L : ℝ
  Cstar : ℝ
  T : ℝ
  ε : ℝ
  mod : ℝ
  hCM : 0≤CM
  hL : 0<L
  hCs : 0<Cstar
  hT : 0<T
  hε : 0<ε
  hmod : 0 ≤ mod
  frequency : 10*P+10 ≤ b*L^2*(T/2)*ε
  ell : ℕ → ℕ
  a : ℕ → ℝ
  ha : ∀ j, 0<a j
  x : (∀ k, ParameterSpace (ell k)) → FixedDatumRaw
  data_ok : ∀ p, (∀ j, p j ∈ parameterBox (a j) (ell j)) → IsFiniteFixedDatum M T (x p)
  measurable_affinity : ∀ N choice t, Measurable (fun p =>
    fixedAffinity N choice (fixedDatumFlows (x p) N) (fixedDatumProfile (x p)) t)
  modulus : ∀ᵐ p ∂(Measure.infinitePi fun k => uniformParameterMeasure (a k) (ell k)),
    ∀ᶠ N in atTop, ∀ choice : FixedQChoice,
      ∀ t ∈ fixedMidTimeInterval T, ∀ s ∈ fixedMidTimeInterval T,
        |fixedAffinity N choice (fixedDatumFlows (x p) N) (fixedDatumProfile (x p)) t -
          fixedAffinity N choice (fixedDatumFlows (x p) N) (fixedDatumProfile (x p)) s| ≤
            mod*Real.sqrt (N*|t-s|)
  blocks : ∀ᶠ N in atTop, Nonempty
    (InfoGramAdmissibleBlock ell a M N c C cI K CM L Cstar T (ε*Real.log N) x)

/-- Exact conclusion of theorem_fixed_finite. The uniform analytic
regularity, frequency selection and block data remain explicit;
no averaged-affinity bound is assumed. -/
theorem infoGram_fixed_finite_from_blocks (M : ℕ) (P c C cI K : ℝ)
    (hP : 1≤P) (hc : 0<c) (hC : 0<C) (hcI : 0<cI) (hK : 0≤K)
    (inputs : ∀ b > 0, Nonempty (InfoGramFiniteFamily M P b c C cI K)) :
    ∃ (T C' : ℝ) (x : FixedDatumRaw) (N₀ : ℕ),
      0 < C' ∧ IsFiniteFixedDatum M T x ∧ 2 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N → ∀ choice : FixedQChoice,
        fixedEventSupProbability T N choice (fixedDatumFlows x N)
          (fixedDatumProfile x) (P*Real.log (N:ℝ)) ≤ C'*(N:ℝ)^(-P) := by
  obtain ⟨b,hb,H⟩ := infoGram_mid_posterior_rate c C cI K hc hC hcI hK
  obtain ⟨A⟩ := inputs b hb
  let U := infoGram_finite_product_datum M A.T A.ell A.a A.ha A.x A.data_ok
  have hA := H A.CM A.L A.Cstar A.T A.ε (10*P+10) A.hCM A.hL A.hCs A.hT A.hε.le
    A.frequency A.ell A.a A.ha M (fun N=>Real.log N) infoGram_log_nat_nonneg A.x
    A.measurable_affinity A.blocks
  refine infoGram_fixed_finite_of_polynomial_mean M P hP A.hT U A.mod 2 A.hmod (by norm_num)
    A.modulus (fun N i=>A.measurable_affinity N i.1 i.2) ?_
  filter_upwards [hA,eventually_ge_atTop (1:ℕ)] with N hN hpos choice t ht
  have hN₀ : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have h := hN choice t ht
  rw [show -((10*P+10)*Real.log (N:ℝ)) = Real.log (N:ℝ) * (-10*P-10) by ring,← Real.rpow_def_of_pos hN₀] at h
  exact h

structure InfoGramSmoothFamily (c C cI K : ℝ) where
  CM : ℝ
  L : ℝ
  Cstar : ℝ
  T : ℝ
  ε : ℝ
  hCM : 0≤CM
  hL : 0<L
  hCs : 0<Cstar
  hT : 0<T
  hε : 0<ε
  ell : ℕ → ℕ
  a : ℕ → ℝ
  ha : ∀ j, 0<a j
  x : (∀ k, ParameterSpace (ell k)) → FixedDatumRaw
  data_ok : ∀ p, (∀ j, p j ∈ parameterBox (a j) (ell j)) → IsSmoothFixedDatum T (x p)
  hm0 : Measurable (fun p => fixedDatumInitial (x p))
  hmf : Measurable (fun p => fixedDatumProfile (x p))
  hmS : Measurable (fun p => fixedDatumFlows (x p))
  hmEvent : ∀ N choice t u, Measurable (fun p => fixedEventProbability N choice
    (fixedDatumFlows (x p) N) (fixedDatumProfile (x p)) t u)
  hmAffinity : ∀ N choice t, Measurable (fun p => fixedAffinity N choice
    (fixedDatumFlows (x p) N) (fixedDatumProfile (x p)) t)
  blocks : ∀ᶠ N in atTop, Nonempty
    (InfoGramAdmissibleBlock ell a 6 N c C cI K CM L Cstar T (ε*fixedLN N) x)

/-- Exact conclusion of theorem_fixed_distribution, with one smooth data
law and the genuine log N/log log N scale. The only assumptions here
are the analytic and measurable-law block inputs. -/
theorem infoGram_fixed_distribution_from_blocks (c C cI K : ℝ)
    (hc : 0<c) (hC : 0<C) (hcI : 0<cI) (hK : 0≤K)
    (A : InfoGramSmoothFamily c C cI K) :
    ∃ (T : ℝ) (L : FixedDataLaw T) (c C : ℝ) (N₀ : ℕ),
      0 < T ∧ 0 < c ∧ 0 < C ∧ 2 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N → ∀ choice : FixedQChoice,
        fixedAveragedEventSupProbability L N choice (c*fixedLN N) ≤
          C*Real.exp (-(c*fixedLN N)) := by
  obtain ⟨b,hb,H⟩ := infoGram_mid_posterior_rate c C cI K hc hC hcI hK
  let d := b*A.L^2*(A.T/2)*A.ε
  have hL0 := A.hL
  have ht0 := A.hT
  have hε0 := A.hε
  have hd : 0<d := by dsimp [d]; positivity
  let U := infoGram_smooth_product_datum A.T A.ell A.a A.ha A.x A.data_ok A.hm0 A.hmf A.hmS A.hmEvent
  have hA := H A.CM A.L A.Cstar A.T A.ε d A.hCM A.hL A.hCs A.hT A.hε.le le_rfl
    A.ell A.a A.ha 6 fixedLN fixedLN_nonneg A.x A.hmAffinity A.blocks
  exact infoGram_fixed_distribution_of_lintegral U A.hT hd (by norm_num : (0:ℝ)<2)
    A.hmAffinity hA

end RieszChaos
