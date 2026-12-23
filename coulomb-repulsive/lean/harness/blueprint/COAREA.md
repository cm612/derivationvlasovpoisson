# V2 — one-dimensional coarea and measurable excursions (D36 independent component)
Source L1472–1491, 1594–1619, 1849–1853. Statements in RepulsiveChaos/Infra/Coarea.lean. All OPEN. Actual radial r of a pair is C¹ at positive separation; AC velocity sufficient; extend on closed endpoints if derivatives there need extension (also can use within versions). Prefix restrictions only.

## Critical values and weighted coarea (~150+150+150 lines)
For C¹ r over real interval, derivative continuous. Critical values image of set S={t∈[0,T]:r'=0} is null by Mathlib addHaar_image_eq_zero_of_det_fderivWithin_eq_zero in ℝ (det of scalar derivative zero), or directly: for α>0 open subset of [-1,T+1] with |r'|<α contains all critical times, decompose into countably many disjoint open intervals, sum lengths≤T+2; image length each ≤α length by MVT, measure of critical image≤α(T+2), α↓0. No multidimensional Sard. Endpoints add only two values.
Open sets {r'>0}∩(0,T) and {r'<0}∩(0,T) decompose into countably many disjoint open intervals, enumerate by distinct rational witness (least rational under fixed countable enumeration). On each interval strict monotonicity by MVT, image is interval open relative ℝ and inverse continuous on it. For measurable nonnegative w, contribution at level ρ of that interval =w(inverse ρ) if in image, else 0, measurable by continuous inverse and indicator. Sum over countable intervals gives measurable function exactly crossingWeight: regularCrossing only points of nonzero derivative, at most one from each component. Use JacobianOneDim.lintegral_image_eq_lintegral_abs_deriv_mul on each monotone interval (MeasurableSet, HasDerivWithinAt from C¹, InjOn); want integrand on image w ∘ inverse, extend outside by zero. RHS ∫ w(t)|r'(t)|; sum via Tonelli on disjoint open components, remaining r'=0 contributes zero even when w=∞ (ENNReal 0*∞=0). Thus coarea identity. Regular values (outside critical+endpoints) preimages in compact [0,T] form finite isolated set: if infinitely many, compact limit same level, and derivative nonzero violates local strict monotonicity. Count crossings and signed order as follows: the sublevel components contained in (0,T) each enter with derivative<0, exit derivative>0; beginning/end components can yield ≤2 unmatched crossings. At each regular ρ, signed sum over crossings equals sum of exit minus entry over complete components plus at most two endpoint terms. Integrate bounded θ'(ρ) weights → usable cancellation. For shallow complete excursion use fundamental theorem of C¹/AC test expression over its interval; at regular levels disjoint interval interiors so no multiple charge in t when integrating ρ over bounded range. On level equal to r at a specified finite removal time, exclude (finite null set).
## Deep count and measurable enumerator (~130+150+150 lines)
DeepExcursion (a,b) endpoints equality, interior strictly below, has point below ρ/2. For two different complete intervals interiors disjoint because if overlap then one endpoint interior other, contradiction equality; if same endpoints identical. Pick any deepest witness c with r(c)<ρ/2; variation over [a,c]+[c,b]≥2(ρ−r(c))>ρ. Since |r'|≤M, ρ<M(b−a), lengths positive. Any finite collection K size k has kρ≤M sum durations≤MT; hence set finite (otherwise arbitrary finite subsets of increasing size contradiction), represent via Finset, card bound. M=0 no deep excursion, T=0 none.
Enumerate rational times q_j in (0,T). For given level ρ with r(q_j)<ρ, connected component of {s∈(0,T):r(s)<ρ} containing q_j has left/right endpoints a_j(ρ)=inf of {t∈[0,q_j]:∀u∈[t,q_j],r(u)<ρ} and b_j sup of corresponding right interval. (Endpoint conventions if touches 0,T: a=0 or b=T; complete only if r endpoints equal ρ; initial/end r<ρ rejected.) For measurability: on r(q_j)<ρ, the endpoint a_j is nonincreasing in ρ, b_j nondecreasing, hence Borel; extend by q_j when predicate fails (piecewise monotone on ray). r continuous ensures all interior below and a,b actual endpoint distances. Deep predicate measurable in ρ: existence rational q_l strictly interior and r(q_l)<ρ/2, plus r endpoints exactly ρ; likewise a<b and valid endpoint checks. First occurrence for duplicate endpoints: q_j is representative if valid and no q_i (i<j) valid with same pair, finite comparisons of measurable endpoints. Count sum over j of indicators (can prove measurable count via sets count≥k finite existential over k distinct naturals); uniform finite bound for ρ∈[1/2,1], define 0 outside. Enumerate kth representative by least index with exactly k earlier accepted reps, a countable measurable disjoint partition. Outside valid count default (0,0). This is deterministic rational enumeration, not a measurable selection theorem or arbitrary choice.
## Increment bound (~100 lines)
At regular levels complete deep exits between s and t form subset of crossings of r in (s,t], per exit at most one interval (same exit forces identical preceding sublevel component by strict interior). Nonnegative weight w≤B gives sum at most B times number of such crossings. Integrating levels in [1/2,1] bound by all levels and coarea with w=1_{Ioc s t}; endpoint level r(t) null so use open horizon in theorem. Technical measurability of sums follows excursion enumeration and countable sum (weight composition), or inequality is a.e. lintegral monotonicity. Critical values null including possible stationary touches; no derivative sign condition needed on actual endpoint except for counting a.e. levels.
For D2b define Y0/Y1 sums deep excursions with endpoint speed restriction, nonnegative bounded weights; new exits on prefixes only (excursions completed before s remain unchanged and count, if prefix restrict same fixed set). Frame weight sum uniform finite by packing. Increment ≤Cλ∫_s^{s'}Σ|w| dt as in paper; uniform over finite frame tests then supremum, so continuous even after taking supremum; ensure first finiteness by integrated coarea and polynomial cap. Shallow transition and deep fast-endpoint terms use oriented crossing formula above.
Nonvacuity r constant gives no passages, r quadratic dip gives finite deep excursion, all constants before weights and level; r C¹, M fixed finite supplied by deterministic speed bound. Verified names: Mathlib/MeasureTheory/Function/JacobianOneDim.lintegral_image_eq_lintegral_abs_deriv_mul, Mathlib/MeasureTheory/Function/Jacobian.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero. Exact checked types in D2a Names file.


## Exact Lean interfaces (D2a checkpoint)

### criticalValues_null

Nonvacuity / order: r constant,T=1; null singleton.

```lean
theorem criticalValues_null (r : ℝ → ℝ) (T : ℝ) (hr : ContDiff ℝ 1 r) :
    volume (CriticalValues r T) = 0
```

### deepExcursion_finite

Nonvacuity / order: r constant,T=1,M=0,ρ=1; empty collection.

```lean
theorem deepExcursion_finite (r : ℝ → ℝ) {T ρ M : ℝ}
    (hT : 0 ≤ T) (hρ : 0 < ρ) (hM : 0 ≤ M)
    (hr : ContDiff ℝ 1 r) (hbound : ∀ t ∈ Icc 0 T, |deriv r t| ≤ M) :
    ∃ es : Finset (ℝ × ℝ),
      (∀ e, e ∈ es ↔ DeepExcursion r T ρ e) ∧
      (∀ e ∈ es, ∀ e' ∈ es, e ≠ e' → Disjoint (Ioo e.1 e.2) (Ioo e'.1 e'.2)) ∧
      (es.card : ℝ) * ρ ≤ M*T
```

### level_coarea

Nonvacuity / order: r constant,w=0; exact.

```lean
theorem level_coarea (r : ℝ → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hr : ContDiff ℝ 1 r) (w : ℝ → ℝ≥0∞) (hw : Measurable w) :
    AEMeasurable (crossingWeight r T w) volume ∧
      (∫⁻ ρ, crossingWeight r T w ρ) =
        (∫⁻ t in Ioo 0 T, w t * ENNReal.ofReal |deriv r t|)
```

### excursions_enumerable

Nonvacuity / order: r constant,T=1,M=0; count zero.

```lean
theorem excursions_enumerable (r : ℝ → ℝ) {T M : ℝ}
    (hT : 0 ≤ T) (hr : ContDiff ℝ 1 r)
    (hM : 0 ≤ M) (hbound : ∀ t ∈ Icc 0 T, |deriv r t| ≤ M) :
    ∃ count : ℝ → ℕ, ∃ pairs : ℕ → ℝ → ℝ × ℝ,
      Measurable count ∧ (∀ n, Measurable (pairs n)) ∧
      ∀ ρ ∈ Icc (1/2:ℝ) 1,
      (∀ n < count ρ, DeepExcursion r T ρ (pairs n ρ)) ∧
      (∀ e, DeepExcursion r T ρ e → ∃ n < count ρ, pairs n ρ = e) ∧
      (∀ i j, i < count ρ → j < count ρ → pairs i ρ = pairs j ρ → i=j)
```

### deep_exits_increment

Nonvacuity / order: r constant,w=0; B=0.

```lean
theorem deep_exits_increment (r : ℝ → ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hr : ContDiff ℝ 1 r) (w : ℝ → ℝ × ℝ → ℝ≥0∞)
    (hwm : Measurable (Function.uncurry w)) (B : ℝ) (hB : 0 ≤ B)
    (hwb : ∀ ρ e, w ρ e ≤ ENNReal.ofReal B) :
    (∫⁻ ρ in Icc (1/2:ℝ) 1,
      ∑' e : ℝ × ℝ, if DeepExcursion r t ρ e ∧ s < e.2 then w ρ e else 0) ≤
      ENNReal.ofReal B * (∫⁻ u in Ioc s t, ENNReal.ofReal |deriv r u|)
```

### crossing_pairs

Nonvacuity / order: r=0,ρ=1,T=1; all sets empty.

```lean
theorem crossing_pairs (r : ℝ → ℝ) {T ρ : ℝ} (hT : 0 ≤ T)
    (hr : ContDiff ℝ 1 r) (hreg : ρ ∉ CriticalValues r T)
    (h0 : r 0 ≠ ρ) (hTρ : r T ≠ ρ) :
    ∃ crossings : Finset ℝ, ∃ passages : Finset (ℝ × ℝ), ∃ unmatched : Finset ℝ,
      (∀ t, t ∈ crossings ↔ regularCrossing r T ρ t) ∧
      (∀ e, e ∈ passages ↔ CompleteExcursion r T ρ e) ∧
      (∀ e ∈ passages, e.1 ∈ crossings ∧ e.2 ∈ crossings ∧
        deriv r e.1 < 0 ∧ 0 < deriv r e.2) ∧
      unmatched ⊆ crossings ∧ unmatched.card ≤ 2 ∧
      (∀ t ∈ crossings, t ∈ unmatched ↔
        ∀ e ∈ passages, t ≠ e.1 ∧ t ≠ e.2)
```
