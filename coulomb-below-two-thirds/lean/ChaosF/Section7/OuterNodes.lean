module

public import ChaosF.Section7.Proofs.OutSmallTests
public import ChaosF.Section7.Proofs.OutFarImpulse
public import ChaosF.Section7.Proofs.OutGapTests
public import ChaosF.Section7.Proofs.OutSmallExterior
public import ChaosF.Section7.Proofs.OutLongContacts
public import ChaosF.Section7.Proofs.OutLongLists
public import ChaosF.Section7.Proofs.OutIsolation
public import ChaosF.Section7.Proofs.OutInheritedSet
public import ChaosF.Section4.StepNodes
public import ChaosF.Section7.Proofs.OutInnerStepList
public import ChaosF.Section7.Proofs.OutGroupTubes
public import ChaosF.Section7.Proofs.OutLongExtDisp
public import ChaosF.Section7.Proofs.OutAllowance
public import ChaosF.Section3.Proofs.WsAll
public import ChaosF.Section7.Proofs.OutAffineCover
public import ChaosF.Section7.Proofs.OutFarRef
public import ChaosF.Section7.Proofs.OutFarRow
public import ChaosF.Section7.Proofs.SquareInherit
public import ChaosF.Section7.OuterDefs

/-! # Part F, Section 7: contacts and the square estimate on outer steps (L6060-6480), statements

The argument is made first on the auxiliary intervals (from the inner steps), then on the outer steps (from the auxiliary intervals); `IsLong` covers both.  Order: `square_inherit` and `inherited_set` give `J`;
`affine_cover` and `group_tubes` cover the true trajectories of the labels of `J ∖ 𝓤` by affine paths; `long_contacts` is the contact lemma; `small_pair_tests`, `far_centred_row`, `far_impulse_test` are product tests; `small_pair_exterior` is the
improved exterior bound; `long_lists` is the assembly, with `near_prices`, `miss_sum`, `ratio_bound`, `square_estimate`, `capped_kernel_rows` of Section 4.
The comparison `h₁² D p^{1/3} ≪ ε` has the margin `6·10^{-5}` at `β = 0.739`; the constants `c` are below it.
-/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical
open scoped ENNReal

namespace S7

/-- **Composition of the square estimates** (L6105-6122): from intervals of length `l'` to an interval of length `l`; `X̄` is always issued from the start of the interval in the direction considered.  By the Lipschitz flow and the triangle inequality in `ℓ²`. -/
theorem square_inherit (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ (N : ℕ) (Z : ℝ → Config N) (n : ℕ) (t : ℕ → ℝ) (l l' A : ℝ), 0 < l' → l' ≤ l → l ≤ 1 → 0 ≤ A → 1 ≤ n → (n : ℝ) * l' ≤ 4 * l → Monotone t → 0 ≤ t 0 → t n ≤ T →
      (∀ k < n, t (k + 1) - t k ≤ l') → ∀ S : Finset (Fin N),
      (∀ k < n, ∀ back : Bool, ∃ s : Fin N → ℝ, (∀ i ∈ S, ∀ u ∈ Icc (t k) (t (k + 1)), let z := E.bar Z (if back then t (k + 1) else t k) u i
        ‖(Z u i).1 - z.1‖ ≤ l' * s i ∧ ‖(Z u i).2 - z.2‖ ≤ s i) ∧ ∑ i ∈ S, s i ^ 2 ≤ A * l') →
      ∀ back : Bool, ∃ s : Fin N → ℝ, (∀ i ∈ S, ∀ u ∈ Icc (t 0) (t n), ‖(Z u i).1 - (E.bar Z (if back then t n else t 0) u i).1‖ ≤ s i) ∧ ∑ i ∈ S, s i ^ 2 ≤ C * A * (l ^ 4 / l') :=
  ChaosF.Proofs.square_inherit_proof T pad Cf cf

/-- **The set `J`** (L6103-6144): from lists on the shorter steps inside `I` with the square estimates (`l' = h_in` or `h_m`), all but `Λ P_I` labels are as in `Inherited`.  Here `(sub i)` are the shorter steps, consecutive, and `S i` their lists. -/
theorem inherited_set (T pad Cf cf Cl : ℝ) (ml m₁ : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ Z : ℝ → Config N, E.Solution Z → ∀ (I : Step N) (U : Finset (Fin N)) (l' : ℝ), I.InTime T → I.d = scd1 N →
      ((I.h = scHm N ∧ l' = scH N) ∨ (I.h = sch1 N ∧ l' = scHm N)) → likelihoodScale N * (I.h / scH N) ≤ I.P →
      ∀ (n : ℕ) (sub : ℕ → Step N) (S : ℕ → Finset (Fin N)), 1 ≤ n → (n : ℝ) * l' ≤ 4 * I.h → (sub 0).a = I.a → (sub (n - 1)).b = I.b → (∀ k < n - 1, (sub k).b = (sub (k + 1)).a) →
        ∑ k ∈ Finset.range n, (sub k).P ≤ Cl * logScale N ^ ml * I.P →
        (∀ k < n, (sub k).h = l' ∧ scd1 N ≤ (sub k).d ∧ (sub k).InTime T ∧ U ⊆ (sub k).J ∧ (sub k).IsList Z (Cl * logScale N ^ ml) m₁ (S k) ∧
          ∀ back, ∃ s : Fin N → ℝ, (∀ i ∈ S k, ∀ u ∈ Icc (sub k).a (sub k).b, ‖(sub k).dev E Z back u i‖ ≤ s i) ∧ ∑ i ∈ S k, s i ^ 2 ≤ Cl * logScale N ^ ml * l') →
        ∃ J : Finset (Fin N), (∀ k < n, (S k)ᶜ ⊆ J) ∧ Inherited E Z { I with J := J } U c (C * logScale N ^ m) :=
  ChaosF.Proofs.out_inherited_set T pad Cf cf Cl ml m₁

/-! ## True trajectories of the regular labels of `J` -/

/-- **Covering by affine paths** (L6180-6242): a bounded repulsive subsystem with exterior impulse `≤ C₀ d/h` on an interval of length `≤ h` stays within `C d` of piecewise affine paths with at most `C (log M)^m` segments, where `M d` bounds its diameter;
the velocities of the segments are bounded by the largest true speed.  Induction on the number of particles, with the convex functions "sum of the `j` largest coordinates". -/
theorem affine_cover (n : ℕ) : ∃ m : ℕ, ∀ CK C₀ : ℝ, 0 < CK → 0 < C₀ → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (K : Pos → Pos), Continuous K → (∃ g : ℝ → ℝ, (∀ r, 0 ≤ g r) ∧ ∀ x, K x = g ‖x‖ • x) → (∀ x, x ≠ 0 → ‖K x‖ ≤ CK / ‖x‖ ^ 2) →
    ∀ (q d h M a b : ℝ), 0 < q → 0 < d → 0 < h → a ≤ b → b - a ≤ h → q * h ^ 2 ≤ c * d ^ 3 → 3 ≤ M → ∀ (X V F : ℝ → Fin n → Pos),
      (∀ i, ∀ u ∈ Icc a b, HasDerivWithinAt (fun u => X u i) (V u i) (Icc a b) u ∧ HasDerivWithinAt (fun u => V u i) (q • ∑ j ∈ Finset.univ.erase i, K (X u i - X u j) + F u i) (Icc a b) u) →
      (∀ i, ContinuousOn (fun u => F u i) (Icc a b)) → (∫ u in a..b, ∑ i, ‖F u i‖) ≤ C₀ * d / h → (∀ u ∈ Icc a b, ∀ i j, ‖X u i - X u j‖ ≤ M * d) →
        ∃ 𝒮 : Fin n → Finset Seg, (∀ i, ((𝒮 i).card : ℝ) ≤ C * Real.log M ^ m ∧ (∀ u ∈ Icc a b, ∃ σ ∈ 𝒮 i, σ.Near (C * d) u (X u i)) ∧
          ∀ σ ∈ 𝒮 i, σ.lo ∈ Icc a b ∧ σ.hi ∈ Icc a b ∧ ∃ u ∈ Icc a b, ‖σ.v‖ ≤ ‖V u i‖ + C * d / h) :=
  ChaosF.Proofs.out_affine_cover n

/-- **The tube tests of the set `J`** (L6146-6180, 6242-6256): the regular groups of Section 3 meeting `J ∖ 𝓤` have exterior impulse `O_L(p H + P_I (h + s²(1/U_m + h/h_s)))`; hence `Λ P_I` segments, counted with their speeds, cover the true trajectories
of the labels of `J ∖ 𝓤` within `C d`. -/
theorem group_tubes (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos) (Cl c₀ : ℝ) (hc₀ : 0 < c₀) (ml : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ (jo : ℕ) (J : Finset (Fin N)) (I : Step N), IsLong R E Z te J jo I → Inherited E Z I (outU R E Z te jo) c₀ (Cl * logScale N ^ ml) →
        ∃ 𝒮 : Finset Seg, ∑ σ ∈ 𝒮, (1 + ‖σ.v‖) ≤ C * logScale N ^ m * I.P ∧ ∀ i ∈ J \ outU R E Z te jo, ∀ u ∈ Icc I.a I.b, ∃ σ ∈ 𝒮, σ.Near (C * I.d) u (Z u i).1 :=
  ChaosF.Proofs.out_group_tubes T pad Cf cf a ha r hr Cl c₀ hc₀ ml

/-- **The contact lemma on longer steps** (L6136-6146, 6256-6272): the bounded components avoiding `J` and the tubes; packing and column sums give the rows as in `C:contact`. -/
theorem long_contacts (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos) (Cl c₀ : ℝ) (hc₀ : 0 < c₀) (ml : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m m₁ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ (jo : ℕ) (J : Finset (Fin N)) (I : Step N), IsLong R E Z te J jo I → Inherited E Z I (outU R E Z te jo) c₀ (Cl * logScale N ^ ml) →
        ∃ S : Finset (Fin N), I.IsContactList E Z ((N : ℝ) ^ (-c₀) * I.d) (C * logScale N ^ m) m₁ S :=
  ChaosF.Proofs.out_long_contacts group_tubes T pad Cf cf a ha r hr Cl c₀ hc₀ ml

/-! ## The smallest pairs -/

/-- **Product tests for the small pairs** (L6284-6338), on longer steps, at each end: `N h⁴ ≪ p h/h_in` for the violation count, and `N² h⁴ σ² ≪ 1`, `N² h ε² u₀⁴ (1 + N h d²) ≪ p`. -/
theorem small_pair_tests (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.Scales → I.d = scd1 N → I.InTime T → ∀ back,
      ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f (I.from' back) N) G ∧ ∀ Z ∈ G, ∃ D : Finset (Fin N),
        (D.card : ℝ) ≤ C * logScale N ^ m * (likelihoodScale N * (I.h / scH N)) ∧ SmallTests E I back (C * logScale N ^ m) Dᶜ Z :=
  ChaosF.Proofs.out_small_pair_tests T pad Cf cf a ha

/-- **The centred force above `r₀ = D p^{1/3}`** at a fixed time: `≤ C r₀` for all labels (variance `q/r₀`, single terms `q/r₀²`, and `p q = r₀³`). -/
theorem far_centred_row (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t ∈ Icc 0 T,
      ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f t N) G ∧ ∀ Z ∈ G, ∀ i, let r₀ := scD N * likelihoodScale N ^ (1 / 3 : ℝ)
        ‖∑ k ∈ Finset.univ.erase i, charge N • outForce χ E.ζ (E.ε N) r₀ ((Z i).1 - (Z k).1) - ChaosF.E E.f t (Z i).1‖ ≤ C * r₀ :=
  ChaosF.Proofs.out_far_centred_row χ hχ T pad Cf cf a ha

/-- The same along the reference paths, at all times of the step at once (time mesh; the flow preserves the product law). -/
theorem far_centred_ref (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.Scales → I.InTime T → ∀ back,
      ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f (I.from' back) N) G ∧ ∀ Z ∈ G, ∀ u ∈ Icc I.a I.b, ∀ i, let r₀ := scD N * likelihoodScale N ^ (1 / 3 : ℝ)
        ‖∑ k ∈ Finset.univ.erase i, charge N • outForce χ E.ζ (E.ε N) r₀ ((I.path E back u (Z i)).1 - (I.path E back u (Z k)).1) - ChaosF.E E.f u (I.path E back u (Z i)).1‖ ≤ C * r₀ :=
  ChaosF.Proofs.out_far_centred_ref χ hχ T pad Cf cf a ha

/-- **The exterior displacement on longer steps** (L6256-6276): with position errors `≤ N^{-c₀} d`, for a target `i` whose centred exterior impulse on the reference array is `≤ Λ h a₀` (`ext:max`, imposed on the targets of `S₁` from both endpoints, L3601-3602 and L3614-3616) and whose omitted sources cost `≤ Λ h (q/d² + h)`: the rows of the derivative times `o(d)`, the omitted sources, and `ext:max` for the reference array. -/
theorem long_ext_disp (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf Cl c₀ : ℝ) (hc₀ : 0 < c₀) (ml m₁ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.Scales → I.d = scd1 N → I.InTime T →
      ∀ Z : ℝ → Config N, E.Solution Z → ∀ S₁ : Finset (Fin N), I.IsContactList E Z ((N : ℝ) ^ (-c₀) * I.d) (Cl * logScale N ^ ml) m₁ S₁ → ∀ back, ∀ i ∈ S₁,
        (∀ t ∈ Icc I.a I.b, ‖impulseVec I.h (I.from' back) t (fun u => outRow (outForce χ E.ζ (E.ε N) I.d) E.f u (I.ref E Z back u) Finset.univ i)‖ ≤ Cl * logScale N ^ ml * (I.h * a0 I.d N)) →
        I.miss E Z (outForce χ E.ζ (E.ε N) I.d) back S₁ i ≤ Cl * logScale N ^ ml * (I.h * (charge N / I.d ^ 2 + I.h)) →
          ∀ t ∈ Icc I.a I.b, ‖extDisp E I χ back Z t i‖ ≤ C * logScale N ^ m * (I.h ^ 2 * (I.h + a0 I.d N)) :=
  ChaosF.Proofs.out_long_ext_disp χ hχ T pad Cf cf Cl c₀ hc₀ ml m₁

/-- **The far reference force above `D` on an outer step** (L6340-6388): conditional Bernstein for the impulses projected to the ball of radius `h D/p`; the discarded parts come from slow encounters in the list, counted by `SmallTests.degree`. -/
theorem far_impulse_test (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a Cl : ℝ) (ha : 0 < a) (ml : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.h = sch1 N → I.d = scd1 N → I.InTime T → ∀ back,
      ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f (I.from' back) N) G ∧ ∀ Z ∈ G, ∀ S : Finset (Fin N), SmallTests E I back (Cl * logScale N ^ ml) S Z → ∀ i ∈ S,
        (∀ k, k ∉ S → ∀ u ∈ Icc I.a I.b, I.h ≤ ‖(I.path E back u (Z i)).1 - (I.path E back u (Z k)).1‖) → ∀ t ∈ Icc I.a I.b, ‖farImp E I χ (scD N) back Z t i‖ ≤ C * logScale N ^ m * (I.h * scD N) :=
  ChaosF.Proofs.out_far_impulse_test χ hχ T pad Cf cf a Cl ha ml

/-- **The exterior bound for small pairs** (L6404-6460): at an isolated member `i` of a small pair the exterior displacement error is at most `N^{-40 η} r_e` (the margin of the scales is `6·10^{-5}`; `ratio_bound` needs `30 η`).  The far part is `far_centred_ref`. -/
theorem small_pair_exterior (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf Cl c₀ : ℝ) (hc₀ : 0 < c₀) (ml m₁ : ℕ) :
    ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.Scales → I.d = scd1 N → I.InTime T → I.P ≤ Cl * logScale N ^ ml * pPlus I.h N →
      ∀ Z : ℝ → Config N, E.Solution Z → ∀ S₀ : Finset (Fin N), I.IsContactList E Z ((N : ℝ) ^ (-c₀) * I.d) (Cl * logScale N ^ ml) m₁ S₀ → ∀ back, SmallTests E I back (Cl * logScale N ^ ml) S₀ (Z (I.from' back)) →
        (∀ u ∈ Icc I.a I.b, ∀ i, let r₀ := scD N * likelihoodScale N ^ (1 / 3 : ℝ)
          ‖∑ k ∈ Finset.univ.erase i, charge N • outForce χ E.ζ (E.ε N) r₀ ((I.ref E Z back u i).1 - (I.ref E Z back u k).1) - ChaosF.E E.f u (I.ref E Z back u i).1‖ ≤ Cl * r₀) →
        ∀ i ∈ S₀, ∀ j ∈ S₀, i ≠ j → Small E I back (Z (I.from' back) i) (Z (I.from' back) j) → Isolated E I Z S₀ i →
          ∀ t ∈ Icc I.a I.b, ‖extDisp E I χ back Z t i‖ ≤ powScale (-40) N * I.pr E back (Z (I.from' back) i) (Z (I.from' back) j) :=
  ChaosF.Proofs.out_small_pair_exterior χ hχ T pad Cf cf Cl c₀ hc₀ ml m₁

/-- **Isolation** (L6392-6404): the labels outside `S₀`, `≤ Λ P_I` in number and of total scaled length `≤ Λ P_I`, approach at most `Λ P_I` members of small pairs of `S₀` within `h`: cover their paths by `Λ P_I` balls of radius `h` and use `SmallTests.ball`. -/
theorem isolation_cost (T pad Cf cf Cl c₀ : ℝ) (hc₀ : 0 < c₀) (ml m₁ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.Scales → I.d = scd1 N → I.InTime T →
      ∀ Z : ℝ → Config N, E.Solution Z → ∀ S₀ : Finset (Fin N), I.IsContactList E Z ((N : ℝ) ^ (-c₀) * I.d) (Cl * logScale N ^ ml) m₁ S₀ → ∀ back, SmallTests E I back (Cl * logScale N ^ ml) S₀ (Z (I.from' back)) →
        ((S₀.filter fun i => (∃ j ∈ S₀, j ≠ i ∧ Small E I back (Z (I.from' back) i) (Z (I.from' back) j)) ∧ ¬ Isolated E I Z S₀ i).card : ℝ) ≤ C * logScale N ^ m * I.P :=
  ChaosF.Proofs.out_isolation_cost T pad Cf cf Cl c₀ hc₀ ml m₁

/-- The bounds `P_I ≤ Λ p_+` for the allowances of the longer steps, from `contact_lists`, (2). -/
theorem long_allowance (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos) :
    ∃ C : ℝ, 0 < C ∧ ∃ m mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ (jo : ℕ) (J : Finset (Fin N)) (I : Step N), IsLong R E Z te J jo I →
        I.InTime T ∧ likelihoodScale N * (I.h / scH N) ≤ I.P ∧ I.P ≤ C * logScale N ^ m * pPlus I.h N :=
  ChaosF.Proofs.out_long_allowance_of ChaosF.Proofs.ws_signed_all T pad Cf cf a ha r hr

/-- **The gap and the rows at the radius `r`** (L8630-8675), on outer steps: `N² h Z₀² (Z₀/r)² ≪ p`, so `≤ Λ p` labels meet the weak visits; the capped rows and columns have means `≤ Λ`. -/
theorem gap_tests (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.h = sch1 N → I.d = scd1 N → I.InTime T → ∀ back,
      ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f (I.from' back) N) G ∧ ∀ Z ∈ G, ∃ D : Finset (Fin N), (D.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧
        (∀ i ∈ Dᶜ, ∀ l ∈ Dᶜ, i ≠ l → ∀ y, scrr N ≤ y → I.pr E back (Z i) (Z l) ≤ y → scZ0 N ≤ y * max (y / I.h) ‖(Z i).2 - (Z l).2‖) ∧
        ∀ i ∈ Dᶜ, ∑ l ∈ Finset.univ.erase i, min 1 (I.Bker E back (scrr N) (Z i) (Z l)) ≤ C * logScale N ^ m ∧ ∑ l ∈ Dᶜ.erase i, min 1 (I.Bker E back (scrr N) (Z l) (Z i)) ≤ C * logScale N ^ m :=
  ChaosF.Proofs.out_gap_tests T pad Cf cf a ha

/-- **The lists on the auxiliary intervals** (assembly): `inherited_set` from the inner lists, `group_tubes`, `long_contacts` (list `S₁`), then the labels of `small_pair_tests`, `capped_kernel_rows`, `near_prices` in both directions and `isolation_cost` are removed
with their components (`S₀`); `long_ext_disp`, `small_pair_exterior`, `ratio_bound`, `square_estimate`, `miss_sum` give `StepList`. -/
theorem aux_lists (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ m m₁ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ jo < nSteps (outerLen T N) te, ∀ k : ℕ, (auxStep R E Z te ∅ jo k).a < (auxStep R E Z te ∅ jo k).b →
        ∃ J S₁ S₀ : Finset (Fin N), Inherited E Z (auxStep R E Z te J jo k) (outU R E Z te jo) c (C * logScale N ^ m) ∧ LongLists (auxStep R E Z te J jo k) E χ Z c (C * logScale N ^ m) m₁ S₁ S₀ :=
  ChaosF.Proofs.out_aux_lists (ChaosF.Proofs.out_inner_step_list S4.inner_lists S4.near_prices S4.inner_prices) S4.near_prices small_pair_tests gap_tests far_impulse_test long_contacts small_pair_exterior χ hχ T pad Cf cf a ha r hr

/-- **The lists on the outer steps** (assembly): as for `aux_lists`, with the auxiliary intervals as the shorter steps, and in addition `gap_tests` and `far_impulse_test`. -/
theorem long_lists (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ m m₁ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ jo < nSteps (outerLen T N) te,
        ∃ J S₁ S₀ : Finset (Fin N), Inherited E Z (outStep R E Z te J jo) (outU R E Z te jo) c (C * logScale N ^ m) ∧ LongLists (outStep R E Z te J jo) E χ Z c (C * logScale N ^ m) m₁ S₁ S₀ :=
  ChaosF.Proofs.out_long_lists aux_lists S4.near_prices small_pair_tests gap_tests far_impulse_test long_contacts small_pair_exterior χ hχ T pad Cf cf a ha r hr

/-- **The frozen list of an inner step** (L3617-3640, 6100): from `inner_lists`, a closed sublist on which all labels outside are treated as omitted; `ratio_bound`, `miss_sum`, `square_estimate` and `S:pointwise`. -/
theorem inner_step_list (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ m m₁ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ j < nSteps (innerLen T N) te,
        ∃ S₀ : Finset (Fin N), StepList (R.inner E Z te j) E χ Z c (C * logScale N ^ m) m₁ S₀ :=
  ChaosF.Proofs.out_inner_step_list S4.inner_lists S4.near_prices S4.inner_prices χ hχ T pad Cf cf a ha r hr

end S7

end ChaosF
