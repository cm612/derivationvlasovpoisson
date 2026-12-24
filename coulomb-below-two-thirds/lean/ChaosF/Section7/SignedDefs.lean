module

public import ChaosF.Section7.RestartDefs

/-! # Part F, Section 8: the signed displacement on outer steps (L8414-9650), and the signed sums of the marker and of the current step, definitions

* In `RestartDefs`: `jimp`, the scaled impulse `J_i^s` of the centred reference force cut at `r = d_+/λ`, with the forward weight `(b₁-u)/h` for both arrays; `Jhat`: the same on the coarse marks, projected to the ball of radius `T₀ = Γ √(q h)`.
* `Uhat` (there): the position variation `U_i(u) = 𝒫_i(u)(\hat J_i)` of the Vlasov path; `dzQ` with this `U` is the paper's `Q`.
* `OutTests` (there): the weighted sums used for `sg:error` with the outside factor `τ`.
* `Xmk`: the variables of a matching for the change of the marker.
* `Tcur`: the frozen displacement `T_{i|j}` of the current step.
-/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical
open scoped ENNReal

namespace S7

open S6

section Signed
variable (F : Pred) {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)

/-! ## The signed sum on a matching -/

/-- `Q` for the pair `ij` when the positions of the array are `Z` and the impulses are those of `Zh`. -/
noncomputable def Qhat (Zh Z : Config N) (i j : Fin N) (t : ℝ) : Pos := dzQ F L (Uhat F L χ Zh Z) Z i j t

/-- The increment of the pair integral under the translation `Q`. -/
noncomputable def incr (Zh Z : Config N) (i j : Fin N) : ℝ :=
  F.mult L.I.a Z i j * F.mark L.I.a Z L.Em i j * (F.workAt L.I.a Z (fun t => ypos F L false Z i j t + Qhat F L χ Zh Z i j t) (Icc L.I.b L.T') i j - F.workAt L.I.a Z (ypos F L false Z i j) (Icc L.I.b L.T') i j)

/-- The same with the positions of the other pairs of the class `C` frozen at the coarse marks. -/
noncomputable def Xinc {n : ℕ} (Zh : Config N) (M : Fin n → Fin N × Fin N) (ξ : Fin N → Pos) (C : Finset (Fin n)) (ω : Fin n → Pos × Pos) (e : Fin n) : ℝ :=
  incr F L χ Zh (shift Zh (freeze M C e (glue M ξ ω))) (M e).1 (M e).2

/-- `J_{ij}`: an enlarged coarse visit of a fast pair during the suffix; `H_{ik}`: the capped kernel on the suffix, on coarse marks. -/
def SufVisit (A : ℝ) (Zh : Config N) (i j : Fin N) : Prop := F.Cand L.I.a Zh A (Icc L.I.b L.T') i j
noncomputable def Hw (Zh : Config N) (i k : Fin N) : ℝ := min 1 (F.Bw L.I.a Zh (Icc L.I.b L.T') i k)
/-- `d_i' = τ ∑_{k ≠ i,j} H_{ik}(|\hat J_i| + |\hat J_k|)`. -/
noncomputable def dprime (Zh : Config N) (i j : Fin N) : ℝ := scTau N * ∑ k ∈ (Finset.univ.erase i).erase j, Hw F L Zh i k * (‖Jhat F L χ Zh i‖ + ‖Jhat F L χ Zh k‖)

/-- Different pairs of the matching are not adjacent in the coarse graph (radius `A R`, whole averaging interval). -/
def NonAdj (s A : ℝ) (Zh : Config N) {n : ℕ} (M : Fin n → Fin N × Fin N) : Prop :=
  ∀ e d, e ≠ d → ∀ u ∈ ({(M e).1, (M e).2} : Finset (Fin N)), ∀ v ∈ ({(M d).1, (M d).2} : Finset (Fin N)), ¬ (F.cgraph s Zh A).Adj u v

/-- `b_{ed} = ∑_{l ∈ d} (B'_{il} + B'_{jl})`, on the averaging interval. -/
noncomputable def bpair (s : ℝ) (Zh : Config N) {n : ℕ} (M : Fin n → Fin N × Fin N) (e d : Fin n) : ℝ :=
  ∑ l ∈ ({(M d).1, (M d).2} : Finset (Fin N)), (min 1 (F.Bw s Zh (Icc F.α F.θ) (M e).1 l) + min 1 (F.Bw s Zh (Icc F.α F.θ) (M e).2 l))

/-- The contribution `c_{ed}` of the pair `d` to `d_i' + d_j'`, and `D₀ = d_i' + d_j'`. -/
noncomputable def cpair (Zh : Config N) {n : ℕ} (M : Fin n → Fin N × Fin N) (e d : Fin n) : ℝ :=
  scTau N * ∑ l ∈ ({(M d).1, (M d).2} : Finset (Fin N)), (Hw F L Zh (M e).1 l * (‖Jhat F L χ Zh (M e).1‖ + ‖Jhat F L χ Zh l‖) + Hw F L Zh (M e).2 l * (‖Jhat F L χ Zh (M e).2‖ + ‖Jhat F L χ Zh l‖))
noncomputable def dpair (Zh : Config N) {n : ℕ} (M : Fin n → Fin N × Fin N) (e : Fin n) : ℝ := dprime F L χ Zh (M e).1 (M e).2 + dprime F L χ Zh (M e).2 (M e).1

/-- A matching for the signed sum: pairs of the coarse list with a coarse visit in the suffix, not adjacent, with the bounds of the prices (L9010-9050, 9430-9450, 9590-9610). -/
structure SignMatch (A Λ : ℝ) (Zh : Config N) (S : Finset (Fin N)) {n : ℕ} (M : Fin n → Fin N × Fin N) : Prop where
  matching : IsMatching M
  mem : ∀ e, (M e).1 ∈ S ∧ (M e).2 ∈ S
  visit : ∀ e, SufVisit F L A Zh (M e).1 (M e).2
  nonadj : NonAdj F L.I.a A Zh M
  first : charge N / scRf N ^ 2 * ∑ e, dpair F L χ Zh M e ≤ Λ * (N * scTau N ^ 4 * L.sq)
  second : charge N / scRf N ^ 2 * ∑ e, dpair F L χ Zh M e ^ 2 ≤ Λ * (scTau N ^ 2 * (N * scTau N ^ 3 * gg N) * L.sq ^ 2)
  price₁ : charge N / scRf N ^ 2 * ∑ e, ∑ d ∈ Finset.univ.erase e, cpair F L χ Zh M e d ≤ Λ * (N * scTau N ^ 4 * L.sq * ff N)
  price₂ : charge N / scRf N ^ 2 * ∑ e, ∑ d ∈ Finset.univ.erase e, (dpair F L χ Zh M e - cpair F L χ Zh M e d) * bpair F L.I.a Zh M e d ≤ Λ * (N * scTau N ^ 6 * L.sq * ff N)

/-! ## The current step -/

/-- `r_c = d_+ N^{-11500 η}`, `Δ_c = h² q/r_c²`. -/
noncomputable def rCur : ℝ := dPlus L.I.h N * powScale (-11500) N
noncomputable def dCur : ℝ := L.I.h ^ 2 * charge N / rCur L ^ 2

/-- `T_{i|j}(t)`, from the coarse marks. -/
noncomputable def Tcur (Zh : Config N) (i j : Fin N) (t : ℝ) : Pos :=
  ∫ u in L.I.a..t, (t - u) • (charge N • ∑ k ∈ (Finset.univ.erase i).erase j, outForce χ F.E.ζ (F.E.ε N) (rCur L) (F.rel L.I.a Zh i k u).1 - ChaosF.E F.E.f u (F.path L.I.a Zh i u).1)

/-- The position difference of the pair with the frozen displacements. -/
noncomputable def ycur (Zh Z : Config N) (i j : Fin N) (t : ℝ) : Pos := (F.rel L.I.a Z i j t).1 + Tcur F L χ Zh i j t - Tcur F L χ Zh j i t

end Signed

/-! ## The change of the marker on one array -/

section Marker
variable (F : Pred) {N : ℕ} (s : ℝ)

/-- The cases of the marker estimate, with the launch time `s`: the profiles `E₁, E₂`, the interval `[t₁, t₂]`, its length scale `a'`, the reach `h'`, the size `α` of the difference of the profiles, and the target `h₀`. -/
inductive MarkCase (P : Prof) (N : ℕ) (α₀ θ s : ℝ) : (E₁ E₂ : ℝ → ℝ) → (t₁ t₂ a' h' α h₀ : ℝ) → Prop
  | outerSuffix (b₁ : ℝ) : s ≤ b₁ → b₁ ≤ θ → b₁ - s ≤ sch1 N → MarkCase P N α₀ θ s (outMark P N s) (outMark P N b₁) b₁ θ (scTau N) (hMark N) (sch1 N / hMark N) (sch1 N)
  | outerStep (b₁ : ℝ) : s ≤ b₁ → b₁ ≤ θ → b₁ - s ≤ sch1 N → MarkCase P N α₀ θ s (outMark P N s) (fun _ => 0) s b₁ (sch1 N) (hMark N) 1 (sch1 N)
  | outerStart : MarkCase P N α₀ θ s (outMark P N s) (fun _ => 0) s θ (scTau N) (hMark N) 1 (scTau N)
  | innerSuffix (a₁ b₁ T' : ℝ) (Ea : ℝ → ℝ) : a₁ ∈ Icc α₀ s → s - a₁ ≤ scH N → s ≤ b₁ → b₁ - s ≤ scH N → b₁ ≤ T' → T' ≤ θ → T' - s ≤ sch1 N → (Ea = inMark a₁ s ∨ Ea = fun _ => 0) →
      MarkCase P N α₀ θ s Ea (inMark s b₁) b₁ T' (sch1 N) (scH N) 1 (scH N)
  | innerStep (a₁ b₁ : ℝ) (Ea : ℝ → ℝ) : a₁ ∈ Icc α₀ s → s - a₁ ≤ scH N → s ≤ b₁ → b₁ ≤ θ → b₁ - s ≤ scH N → (Ea = inMark a₁ s ∨ Ea = fun _ => 0) →
      MarkCase P N α₀ θ s Ea (fun _ => 0) s b₁ (scH N) (scH N) 1 (scH N)

/-- The variable of the pair `e` for the change of the marker, the other pairs of `C` being frozen at the coarse marks. -/
noncomputable def Xmk {n : ℕ} (E₁ E₂ : ℝ → ℝ) (Zh : Config N) (J : Set ℝ) (M : Fin n → Fin N × Fin N) (ξ : Fin N → Pos) (C : Finset (Fin n)) (ω : Fin n → Pos × Pos) (e : Fin n) : ℝ :=
  let Z := shift Zh (freeze M C e (glue M ξ ω))
  (F.mark s Z E₁ (M e).1 (M e).2 - F.mark s Z E₂ (M e).1 (M e).2) * F.Xval s Zh J M ξ C ω e

/-- An enlarged coarse encounter of `i` and `k` near the launch time. -/
def MarkEnc (Zh : Config N) (h' : ℝ) (i k : Fin N) : Prop := ∃ t ∈ Icc F.α F.θ, |t - s| ≤ 4 * h' ∧ ‖(F.rel s Zh i k t).1‖ ≤ 7 * scRf N

/-- A matching of triples (L6975-7010): the pairs have a coarse visit in `[t₁, t₂]`, the third label `w e` has an encounter with one of the two near the launch time, all triples are disjoint, different pairs are not adjacent, and `new:other` holds. -/
structure MarkMatch (A Λ : ℝ) (Zh : Config N) (S : Finset (Fin N)) (t₁ t₂ a' h' : ℝ) {n : ℕ} (M : Fin n → Fin N × Fin N) (w : Fin n → Fin N) : Prop where
  matching : IsMatching M
  mem : ∀ e, (M e).1 ∈ S ∧ (M e).2 ∈ S
  cand : ∀ e, F.Cand s Zh A (Icc t₁ t₂) (M e).1 (M e).2
  inj : Function.Injective w
  third : ∀ e d, w e ≠ (M d).1 ∧ w e ≠ (M d).2
  enc : ∀ e, MarkEnc F s Zh h' (M e).1 (w e) ∨ MarkEnc F s Zh h' (M e).2 (w e)
  nonadj : NonAdj F s A Zh M
  count : (n : ℝ) ≤ Λ * (N * ff N * (N * h' * scRf N ^ 2) * (a' / scTau N) + likelihoodScale N)
  other : ∑ e, ∑ d ∈ Finset.univ.erase e, bpair F s Zh M e d ≤ Λ * (N * ff N * (N * h' * scRf N ^ 2) * (scTau N ^ 2 * ff N * (N * h' * scRf N ^ 2)) + likelihoodScale N)

end Marker

end S7

end ChaosF
